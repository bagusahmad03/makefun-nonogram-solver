// Nonogram solver for make.fun bounty nonogram-solver-01-run-20261202 (program/v1).
//
// Reads every instance under MAKEFUN_INPUT_DIR (default /input): <id>/puzzle.txt holds
// "width height", then one clue line per row, then one clue line per column (run lengths
// separated by spaces, "0" for an empty line). Writes <id>/solution.txt under
// MAKEFUN_OUTPUT_DIR (default /output): height lines of width '#' / '.' characters.
//
// Three cooperating methods, all deterministic:
//   1. Exact line solving + propagation. Each row/column is solved with a
//      forward/backward dynamic program over (position, clue index, current run
//      length) that accounts for every placement of the clue blocks consistent with
//      the cells already known, so a cell filled (or empty) in all of them is forced
//      and a line with no placement is a contradiction. Forced cells are written back
//      and the perpendicular lines re-solved, iterated to a fixed point.
//   2. Depth-first search for puzzles propagation nearly finishes: branch on the most
//      constrained line's placements when it has only a few left, otherwise on the
//      unknown cell whose row and column have the fewest placements, re-propagating
//      at every node.
//   3. Belief propagation with decimation for large puzzles, where line logic alone
//      determines almost nothing (the generator plants a random grid, so clues are
//      loose until the grid is nearly full). Row and column lines are factors in a
//      factor graph; each factor sends every cell a log-odds message computed by the
//      same automaton DP weighted by the messages arriving from the other dimension.
//      Messages iterate to a near fixed point, then the most confident cells are
//      fixed, exact propagation runs, and the cycle repeats. A contradiction restarts
//      the process with seeded message noise and a different damping factor.
// A global deadline keeps the run inside the harness wall budget (60 s): small
// puzzles are finished first, the remaining time is shared between the large ones,
// and a format-valid grid is written for every instance before any search starts, so
// every instance is always answered.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const GLOBAL_BUDGET_MS = 52_000;
const COUNT_CAP = 512;
const LINE_BRANCH_MAX = 8;
// Unknown-cell ceiling for trying plain DFS before belief propagation.
const DFS_UNKNOWN_LIMIT = 700;
// Belief-propagation messages are log-odds, clamped to this range so weights never
// underflow to exactly zero.
const MSG_CLAMP = 12;
const MSG_FORCED = 30;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n').map((l) => l.trim());
  const [width, height] = lines[0]!.split(/\s+/).map(Number) as [number, number];
  const clue = (l: string): number[] => (l === '0' || l === '' ? [] : l.split(/\s+/).map(Number));
  const rows: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y] ?? '0'));
  const cols: number[][] = [];
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x] ?? '0'));
  return { width, height, rows, cols };
}

/** Growable scratch buffers shared by the line DPs, to keep allocation out of hot loops. */
class Scratch {
  u8a = new Uint8Array(0);
  u8b = new Uint8Array(0);
  f64a = new Float64Array(0);
  f64b = new Float64Array(0);
  ensureU8(size: number): void {
    if (this.u8a.length < size) {
      this.u8a = new Uint8Array(size);
      this.u8b = new Uint8Array(size);
    }
  }
  ensureF64(size: number): void {
    if (this.f64a.length < size) {
      this.f64a = new Float64Array(size);
      this.f64b = new Float64Array(size);
    }
  }
}

interface LineOutcome {
  contradiction: boolean;
  line: Uint8Array;
  count: number;
}

/**
 * Solve one line exactly. State = (clue index, length of the run currently open).
 * Forward reachability + placement counts, backward feasibility; a cell that is
 * filled (empty) in every surviving placement is forced.
 */
function solveLine(clues: number[], line: Uint8Array, scratch: Scratch): LineOutcome {
  const n = line.length;
  const k = clues.length;
  const maxRun = k === 0 ? 0 : Math.max(...clues);
  const stride = maxRun + 1;
  const states = (k + 1) * stride;
  const size = (n + 1) * states;
  scratch.ensureU8(size);
  scratch.ensureF64(size);
  const fwd = scratch.u8a;
  const bwd = scratch.u8b;
  const cnt = scratch.f64a;
  fwd.fill(0, 0, size);
  bwd.fill(0, 0, size);
  cnt.fill(0, 0, size);
  const id = (ci: number, run: number): number => ci * stride + run;
  const maxRunOf = (ci: number): number => (ci < k ? clues[ci]! : 0);

  fwd[id(0, 0)] = 1;
  cnt[id(0, 0)] = 1;
  for (let p = 0; p < n; p++) {
    const cell = line[p]!;
    const base = p * states;
    const next = (p + 1) * states;
    for (let ci = 0; ci <= k; ci++) {
      const mr = maxRunOf(ci);
      for (let run = 0; run <= mr; run++) {
        const s = id(ci, run);
        if (!fwd[base + s]) continue;
        const c = cnt[base + s]!;
        if (cell !== FILLED) {
          let ns = -1;
          if (run === 0) ns = id(ci, 0);
          else if (ci < k && run === clues[ci]) ns = id(ci + 1, 0);
          if (ns >= 0) {
            fwd[next + ns] = 1;
            cnt[next + ns] = Math.min(COUNT_CAP, cnt[next + ns]! + c);
          }
        }
        if (cell !== EMPTY && ci < k && run < clues[ci]!) {
          const ns = id(ci, run + 1);
          fwd[next + ns] = 1;
          cnt[next + ns] = Math.min(COUNT_CAP, cnt[next + ns]! + c);
        }
      }
    }
  }

  const accept = (ci: number, run: number): boolean =>
    (ci === k && run === 0) || (k > 0 && ci === k - 1 && run === clues[k - 1]);
  let count = 0;
  const lastBase = n * states;
  for (let ci = 0; ci <= k; ci++) {
    const mr = maxRunOf(ci);
    for (let run = 0; run <= mr; run++) if (accept(ci, run)) count += cnt[lastBase + id(ci, run)]!;
  }
  count = Math.min(COUNT_CAP, count);
  if (count === 0) return { contradiction: true, line, count: 0 };

  for (let ci = 0; ci <= k; ci++) {
    const mr = maxRunOf(ci);
    for (let run = 0; run <= mr; run++) if (accept(ci, run)) bwd[lastBase + id(ci, run)] = 1;
  }
  for (let p = n - 1; p >= 0; p--) {
    const cell = line[p]!;
    const base = p * states;
    const next = (p + 1) * states;
    for (let ci = 0; ci <= k; ci++) {
      const mr = maxRunOf(ci);
      for (let run = 0; run <= mr; run++) {
        const s = id(ci, run);
        if (!fwd[base + s]) continue;
        let ok = false;
        if (cell !== FILLED) {
          if (run === 0 && bwd[next + id(ci, 0)]) ok = true;
          else if (ci < k && run === clues[ci] && bwd[next + id(ci + 1, 0)]) ok = true;
        }
        if (!ok && cell !== EMPTY && ci < k && run < clues[ci]! && bwd[next + id(ci, run + 1)]) ok = true;
        if (ok) bwd[base + s] = 1;
      }
    }
  }

  const out = Uint8Array.from(line);
  for (let p = 0; p < n; p++) {
    const cell = line[p]!;
    const base = p * states;
    const next = (p + 1) * states;
    let canFill = false;
    let canEmpty = false;
    for (let ci = 0; ci <= k && !(canFill && canEmpty); ci++) {
      const mr = maxRunOf(ci);
      for (let run = 0; run <= mr; run++) {
        const s = id(ci, run);
        if (!fwd[base + s] || !bwd[base + s]) continue;
        if (cell !== FILLED) {
          if (run === 0 && bwd[next + id(ci, 0)]) canEmpty = true;
          else if (ci < k && run === clues[ci] && bwd[next + id(ci + 1, 0)]) canEmpty = true;
        }
        if (cell !== EMPTY && ci < k && run < clues[ci]! && bwd[next + id(ci, run + 1)]) canFill = true;
        if (canFill && canEmpty) break;
      }
    }
    if (!canFill && !canEmpty) return { contradiction: true, line, count: 0 };
    if (canFill && !canEmpty) out[p] = FILLED;
    else if (canEmpty && !canFill) out[p] = EMPTY;
  }
  return { contradiction: false, line: out, count };
}

/** Every placement of a line consistent with its known cells, up to `limit`. */
function placementsOf(clues: number[], line: Uint8Array, limit: number): Uint8Array[] {
  const n = line.length;
  const k = clues.length;
  const maxRun = k === 0 ? 0 : Math.max(...clues);
  const stride = maxRun + 1;
  const states = (k + 1) * stride;
  const id = (ci: number, run: number): number => ci * stride + run;
  const accept = (ci: number, run: number): boolean =>
    (ci === k && run === 0) || (k > 0 && ci === k - 1 && run === clues[k - 1]);
  const moves = (p: number, ci: number, run: number): { ns: number; filled: boolean }[] => {
    const out: { ns: number; filled: boolean }[] = [];
    const cell = line[p]!;
    if (cell !== FILLED) {
      if (run === 0) out.push({ ns: id(ci, 0), filled: false });
      else if (ci < k && run === clues[ci]) out.push({ ns: id(ci + 1, 0), filled: false });
    }
    if (cell !== EMPTY && ci < k && run < clues[ci]!) out.push({ ns: id(ci, run + 1), filled: true });
    return out;
  };
  const bwd: Uint8Array[] = [];
  for (let p = 0; p <= n; p++) bwd.push(new Uint8Array(states));
  for (let ci = 0; ci <= k; ci++)
    for (let run = 0; run <= maxRun; run++) if (accept(ci, run)) bwd[n]![id(ci, run)] = 1;
  for (let p = n - 1; p >= 0; p--) {
    for (let ci = 0; ci <= k; ci++) {
      for (let run = 0; run <= maxRun; run++) {
        for (const m of moves(p, ci, run)) {
          if (bwd[p + 1]![m.ns]) {
            bwd[p]![id(ci, run)] = 1;
            break;
          }
        }
      }
    }
  }
  const results: Uint8Array[] = [];
  const cur = new Uint8Array(n);
  const walk = (p: number, ci: number, run: number): void => {
    if (results.length >= limit) return;
    if (p === n) {
      if (accept(ci, run)) results.push(Uint8Array.from(cur));
      return;
    }
    for (const m of moves(p, ci, run)) {
      if (!bwd[p + 1]![m.ns]) continue;
      cur[p] = m.filled ? FILLED : EMPTY;
      walk(p + 1, Math.floor(m.ns / stride), m.ns % stride);
      if (results.length >= limit) return;
    }
  };
  walk(0, 0, 0);
  return results;
}

/**
 * Weighted line DP for belief propagation. `hard[p]` is -1 (free), 0 (empty) or 1
 * (filled); `inc[p]` is the incoming log-odds for cell p from the other dimension.
 * Returns the outgoing log-odds per cell (the log ratio of total placement weight
 * with the cell filled vs empty, excluding the cell's own incoming message), or
 * null when no placement carries positive weight.
 */
function lineMessages(
  clues: number[],
  hard: Int8Array,
  inc: Float64Array,
  scratch: Scratch,
): Float64Array | null {
  const n = hard.length;
  const k = clues.length;
  const maxRun = k === 0 ? 0 : Math.max(...clues);
  const stride = maxRun + 1;
  const states = (k + 1) * stride;
  const size = (n + 1) * states;
  scratch.ensureF64(size);
  const fwd = scratch.f64a;
  const bwd = scratch.f64b;
  fwd.fill(0, 0, size);
  bwd.fill(0, 0, size);
  const id = (ci: number, run: number): number => ci * stride + run;
  const maxRunOf = (ci: number): number => (ci < k ? clues[ci]! : 0);

  const w1 = new Float64Array(n);
  const w0 = new Float64Array(n);
  for (let p = 0; p < n; p++) {
    if (hard[p] === 1) {
      w1[p] = 1;
      w0[p] = 0;
    } else if (hard[p] === 0) {
      w1[p] = 0;
      w0[p] = 1;
    } else {
      const s = 1 / (1 + Math.exp(-inc[p]!));
      w1[p] = s;
      w0[p] = 1 - s;
    }
  }

  fwd[id(0, 0)] = 1;
  for (let p = 0; p < n; p++) {
    const base = p * states;
    const next = (p + 1) * states;
    const wp0 = w0[p]!;
    const wp1 = w1[p]!;
    for (let ci = 0; ci <= k; ci++) {
      const mr = maxRunOf(ci);
      for (let run = 0; run <= mr; run++) {
        const v = fwd[base + id(ci, run)]!;
        if (!v) continue;
        if (wp0 > 0) {
          if (run === 0) fwd[next + id(ci, 0)] = fwd[next + id(ci, 0)]! + v * wp0;
          else if (ci < k && run === clues[ci]) fwd[next + id(ci + 1, 0)] = fwd[next + id(ci + 1, 0)]! + v * wp0;
        }
        if (wp1 > 0 && ci < k && run < clues[ci]!) {
          fwd[next + id(ci, run + 1)] = fwd[next + id(ci, run + 1)]! + v * wp1;
        }
      }
    }
    let mx = 0;
    for (let s = 0; s < states; s++) if (fwd[next + s]! > mx) mx = fwd[next + s]!;
    if (mx === 0) return null;
    for (let s = 0; s < states; s++) fwd[next + s] = fwd[next + s]! / mx;
  }

  const accept = (ci: number, run: number): boolean =>
    (ci === k && run === 0) || (k > 0 && ci === k - 1 && run === clues[k - 1]);
  const lastBase = n * states;
  for (let ci = 0; ci <= k; ci++) {
    const mr = maxRunOf(ci);
    for (let run = 0; run <= mr; run++) if (accept(ci, run)) bwd[lastBase + id(ci, run)] = 1;
  }
  for (let p = n - 1; p >= 0; p--) {
    const base = p * states;
    const next = (p + 1) * states;
    const wp0 = w0[p]!;
    const wp1 = w1[p]!;
    let mx = 0;
    for (let ci = 0; ci <= k; ci++) {
      const mr = maxRunOf(ci);
      for (let run = 0; run <= mr; run++) {
        let sum = 0;
        if (wp0 > 0) {
          if (run === 0) sum += wp0 * bwd[next + id(ci, 0)]!;
          else if (ci < k && run === clues[ci]) sum += wp0 * bwd[next + id(ci + 1, 0)]!;
        }
        if (wp1 > 0 && ci < k && run < clues[ci]!) sum += wp1 * bwd[next + id(ci, run + 1)]!;
        bwd[base + id(ci, run)] = sum;
        if (sum > mx) mx = sum;
      }
    }
    if (mx === 0) return null;
    for (let s = 0; s < states; s++) bwd[base + s] = bwd[base + s]! / mx;
  }

  const out = new Float64Array(n);
  for (let p = 0; p < n; p++) {
    const base = p * states;
    const next = (p + 1) * states;
    const wp0 = w0[p]!;
    const wp1 = w1[p]!;
    let m1 = 0;
    let m0 = 0;
    for (let ci = 0; ci <= k; ci++) {
      const mr = maxRunOf(ci);
      for (let run = 0; run <= mr; run++) {
        const fv = fwd[base + id(ci, run)]!;
        if (!fv) continue;
        if (wp0 > 0) {
          if (run === 0) m0 += fv * bwd[next + id(ci, 0)]!;
          else if (ci < k && run === clues[ci]) m0 += fv * bwd[next + id(ci + 1, 0)]!;
        }
        if (wp1 > 0 && ci < k && run < clues[ci]!) m1 += fv * bwd[next + id(ci, run + 1)]!;
      }
    }
    if (m1 === 0 && m0 === 0) return null;
    if (m0 === 0) out[p] = MSG_FORCED;
    else if (m1 === 0) out[p] = -MSG_FORCED;
    else out[p] = Math.log(m1 / m0);
  }
  return out;
}

class Solver {
  readonly width: number;
  readonly height: number;
  readonly rowClues: number[][];
  readonly colClues: number[][];
  readonly scratch = new Scratch();
  nodes = 0;

  constructor(p: Puzzle) {
    this.width = p.width;
    this.height = p.height;
    this.rowClues = p.rows;
    this.colClues = p.cols;
  }

  getLine(grid: Uint8Array, isRow: boolean, idx: number): Uint8Array {
    const { width, height } = this;
    if (isRow) return grid.slice(idx * width, (idx + 1) * width);
    const line = new Uint8Array(height);
    for (let y = 0; y < height; y++) line[y] = grid[y * width + idx]!;
    return line;
  }

  setLine(grid: Uint8Array, isRow: boolean, idx: number, line: Uint8Array): void {
    const { width, height } = this;
    if (isRow) grid.set(line, idx * width);
    else for (let y = 0; y < height; y++) grid[y * width + idx] = line[y]!;
  }

  /**
   * Propagate forced cells to a fixed point. `seed` holds dirty lines encoded as
   * row y -> y, column x -> height + x; without it every line starts dirty.
   * Returns false on contradiction.
   */
  propagate(grid: Uint8Array, seed?: number[]): boolean {
    const { width, height } = this;
    const total = height + width;
    const inQueue = new Uint8Array(total);
    const queue: number[] = [];
    const push = (code: number): void => {
      if (!inQueue[code]) {
        inQueue[code] = 1;
        queue.push(code);
      }
    };
    if (seed) for (const c of seed) push(c);
    else for (let c = 0; c < total; c++) push(c);

    while (queue.length > 0) {
      const code = queue.pop()!;
      inQueue[code] = 0;
      const isRow = code < height;
      const idx = isRow ? code : code - height;
      const clues = isRow ? this.rowClues[idx]! : this.colClues[idx]!;
      const before = this.getLine(grid, isRow, idx);
      const res = solveLine(clues, before, this.scratch);
      if (res.contradiction) return false;
      let changed = false;
      for (let i = 0; i < before.length; i++) {
        if (res.line[i] !== before[i]) {
          changed = true;
          push(isRow ? height + i : i);
        }
      }
      if (changed) this.setLine(grid, isRow, idx, res.line);
    }
    return true;
  }

  isComplete(grid: Uint8Array): boolean {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  countUnknown(grid: Uint8Array): number {
    let c = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) c++;
    return c;
  }

  private lineCounts(grid: Uint8Array): { rows: number[]; cols: number[] } {
    const { width, height } = this;
    const rows = new Array<number>(height).fill(1);
    const cols = new Array<number>(width).fill(1);
    for (let y = 0; y < height; y++) {
      const line = this.getLine(grid, true, y);
      if (line.includes(UNKNOWN)) rows[y] = solveLine(this.rowClues[y]!, line, this.scratch).count;
    }
    for (let x = 0; x < width; x++) {
      const line = this.getLine(grid, false, x);
      if (line.includes(UNKNOWN)) cols[x] = solveLine(this.colClues[x]!, line, this.scratch).count;
    }
    return { rows, cols };
  }

  /**
   * Depth-first search over an already-propagated grid. Returns a completed grid,
   * or null when this branch is dead or the deadline has passed.
   */
  search(grid: Uint8Array, deadline: number): Uint8Array | null {
    this.nodes++;
    if ((this.nodes & 31) === 0 && Date.now() > deadline) return null;
    if (this.isComplete(grid)) return grid;
    if (Date.now() > deadline) return null;

    const { width, height } = this;
    const counts = this.lineCounts(grid);

    let bestIsRow = true;
    let bestIdx = -1;
    let bestCount = Infinity;
    for (let y = 0; y < height; y++) {
      if (counts.rows[y]! > 1 && counts.rows[y]! < bestCount) {
        bestCount = counts.rows[y]!;
        bestIsRow = true;
        bestIdx = y;
      }
    }
    for (let x = 0; x < width; x++) {
      if (counts.cols[x]! > 1 && counts.cols[x]! < bestCount) {
        bestCount = counts.cols[x]!;
        bestIsRow = false;
        bestIdx = x;
      }
    }
    if (bestIdx < 0) return null;

    if (bestCount <= LINE_BRANCH_MAX) {
      const clues = bestIsRow ? this.rowClues[bestIdx]! : this.colClues[bestIdx]!;
      const line = this.getLine(grid, bestIsRow, bestIdx);
      for (const placement of placementsOf(clues, line, LINE_BRANCH_MAX)) {
        const next = Uint8Array.from(grid);
        this.setLine(next, bestIsRow, bestIdx, placement);
        const seed: number[] = [];
        for (let i = 0; i < placement.length; i++) {
          if (placement[i] !== line[i]) seed.push(bestIsRow ? height + i : i);
        }
        if (!this.propagate(next, seed)) continue;
        const solved = this.search(next, deadline);
        if (solved) return solved;
        if (Date.now() > deadline) return null;
      }
      return null;
    }

    let bestCell = -1;
    let bestScore = Infinity;
    for (let y = 0; y < height; y++) {
      for (let x = 0; x < width; x++) {
        if (grid[y * width + x] !== UNKNOWN) continue;
        const score = counts.rows[y]! * counts.cols[x]!;
        if (score < bestScore) {
          bestScore = score;
          bestCell = y * width + x;
        }
      }
    }
    if (bestCell < 0) return null;
    const bx = bestCell % width;
    const by = Math.floor(bestCell / width);
    for (const value of [FILLED, EMPTY]) {
      const next = Uint8Array.from(grid);
      next[bestCell] = value;
      if (!this.propagate(next, [by, height + bx])) continue;
      const solved = this.search(next, deadline);
      if (solved) return solved;
      if (Date.now() > deadline) return null;
    }
    return null;
  }

  /**
   * Belief propagation with decimation over a propagated grid. Fixes the most
   * confident cells in batches, re-propagating exactly after each batch. On a
   * contradiction it restarts from the initial grid with seeded message noise.
   * Returns the most-fixed grid reached and whether it is complete.
   */
  beliefPropagate(
    initial: Uint8Array,
    deadline: number,
    seedBase: number,
    noiseAmp = 0,
  ): { grid: Uint8Array; solved: boolean; beliefs: Float64Array } {
    const { width: W, height: H } = this;
    const N = W * H;
    const scratch = new Scratch();
    let bestGrid = Uint8Array.from(initial);
    let bestUnknown = this.countUnknown(initial);
    let bestBeliefs = new Float64Array(N);
    let rngState = seedBase | 0;
    const rnd = (): number => {
      rngState |= 0;
      rngState = (rngState + 0x6d2b79f5) | 0;
      let t = Math.imul(rngState ^ (rngState >>> 15), 1 | rngState);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };

    const hardRow = new Int8Array(W);
    const hardCol = new Int8Array(H);
    const incRow = new Float64Array(W);
    const incCol = new Float64Array(H);

    for (let restart = 0; restart < 24; restart++) {
      if (Date.now() > deadline) break;
      const grid = Uint8Array.from(initial);
      const msgR = new Float64Array(N);
      const msgC = new Float64Array(N);
      const amp = restart === 0 ? noiseAmp : 1.0;
      if (amp > 0) {
        for (let i = 0; i < N; i++) {
          msgR[i] = (rnd() - 0.5) * amp;
          msgC[i] = (rnd() - 0.5) * amp;
        }
      }
      const damp = [0.6, 0.45, 0.3][restart % 3]!;
      const batchFrac = [0.015, 0.008, 0.025][restart % 3]!;
      const sweepMax = [16, 24, 12][restart % 3]!;
      let contradicted = false;

      while (!contradicted && Date.now() <= deadline) {
        // Message-passing sweeps.
        for (let sweep = 0; sweep < sweepMax && !contradicted; sweep++) {
          let maxDelta = 0;
          for (let y = 0; y < H; y++) {
            let anyFree = false;
            for (let x = 0; x < W; x++) {
              const i = y * W + x;
              const g = grid[i]!;
              hardRow[x] = g === UNKNOWN ? -1 : g === FILLED ? 1 : 0;
              incRow[x] = msgC[i]!;
              if (g === UNKNOWN) anyFree = true;
            }
            if (!anyFree) continue;
            const out = lineMessages(this.rowClues[y]!, hardRow, incRow, scratch);
            if (!out) {
              contradicted = true;
              break;
            }
            for (let x = 0; x < W; x++) {
              const i = y * W + x;
              if (grid[i] !== UNKNOWN) continue;
              const nv = Math.max(-MSG_CLAMP, Math.min(MSG_CLAMP, msgR[i]! + damp * (out[x]! - msgR[i]!)));
              const d = Math.abs(nv - msgR[i]!);
              if (d > maxDelta) maxDelta = d;
              msgR[i] = nv;
            }
          }
          if (contradicted) break;
          for (let x = 0; x < W; x++) {
            let anyFree = false;
            for (let y = 0; y < H; y++) {
              const i = y * W + x;
              const g = grid[i]!;
              hardCol[y] = g === UNKNOWN ? -1 : g === FILLED ? 1 : 0;
              incCol[y] = msgR[i]!;
              if (g === UNKNOWN) anyFree = true;
            }
            if (!anyFree) continue;
            const out = lineMessages(this.colClues[x]!, hardCol, incCol, scratch);
            if (!out) {
              contradicted = true;
              break;
            }
            for (let y = 0; y < H; y++) {
              const i = y * W + x;
              if (grid[i] !== UNKNOWN) continue;
              const nv = Math.max(-MSG_CLAMP, Math.min(MSG_CLAMP, msgC[i]! + damp * (out[y]! - msgC[i]!)));
              const d = Math.abs(nv - msgC[i]!);
              if (d > maxDelta) maxDelta = d;
              msgC[i] = nv;
            }
          }
          if (maxDelta < 0.02) break;
          if ((sweep & 3) === 3 && Date.now() > deadline) break;
        }
        if (contradicted) break;

        // Decimation: fix the most confident free cells.
        const cand: { conf: number; idx: number }[] = [];
        for (let i = 0; i < N; i++) {
          if (grid[i] === UNKNOWN) cand.push({ conf: Math.abs(msgR[i]! + msgC[i]!), idx: i });
        }
        if (cand.length === 0) break;
        cand.sort((a, b) => b.conf - a.conf || a.idx - b.idx);
        let batch = Math.max(1, Math.floor(cand.length * batchFrac));
        const cap = Math.max(batch, Math.floor(cand.length * 0.05));
        while (batch < cap && batch < cand.length && cand[batch]!.conf >= 11) batch++;
        const snapshot = Uint8Array.from(grid);
        const seeds: number[] = [];
        for (let j = 0; j < batch; j++) {
          const i = cand[j]!.idx;
          grid[i] = msgR[i]! + msgC[i]! >= 0 ? FILLED : EMPTY;
          seeds.push(Math.floor(i / W), H + (i % W));
        }
        if (!this.propagate(grid, seeds)) {
          // The batch jointly overreached: restore and fix only the single most
          // confident cell; if even that contradicts, its belief has the wrong
          // sign, so fix the opposite value instead.
          const top = cand[0]!.idx;
          const topSeeds = [Math.floor(top / W), H + (top % W)];
          grid.set(snapshot);
          grid[top] = msgR[top]! + msgC[top]! >= 0 ? FILLED : EMPTY;
          if (!this.propagate(grid, topSeeds)) {
            grid.set(snapshot);
            grid[top] = msgR[top]! + msgC[top]! >= 0 ? EMPTY : FILLED;
            if (!this.propagate(grid, topSeeds)) {
              contradicted = true;
              break;
            }
          }
        }
        const unk = this.countUnknown(grid);
        if (unk < bestUnknown) {
          bestUnknown = unk;
          bestGrid = Uint8Array.from(grid);
          for (let i = 0; i < N; i++) bestBeliefs[i] = msgR[i]! + msgC[i]!;
        }
        if (unk === 0) {
          const beliefs = new Float64Array(N);
          for (let i = 0; i < N; i++) beliefs[i] = msgR[i]! + msgC[i]!;
          return { grid, solved: true, beliefs };
        }
        // Hand a nearly-complete grid to exact search, which finishes it faster
        // and more reliably than further decimation rounds.
        if (unk <= 48) {
          const beliefs = new Float64Array(N);
          for (let i = 0; i < N; i++) beliefs[i] = msgR[i]! + msgC[i]!;
          return { grid, solved: false, beliefs };
        }
      }
      if (!contradicted) break; // deadline reached mid-run; keep best grid
    }
    return { grid: bestGrid, solved: bestUnknown === 0, beliefs: bestBeliefs };
  }

  /**
   * Repair a belief-propagation grid that exact search proved unsatisfiable: some
   * decimated cells are wrong. Try flipping fixed cells one at a time, least
   * confident first (cells in tight lines first), re-propagating and finishing
   * with search after each flip. Returns a completed grid or null.
   */
  repairByFlipping(grid: Uint8Array, beliefs: Float64Array, deadline: number): Uint8Array | null {
    const { width: W, height: H } = this;
    const counts = this.lineCounts(grid);
    const cand: { idx: number; conf: number; tight: number }[] = [];
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (grid[i] === UNKNOWN) continue;
        const tight = Math.min(counts.rows[y]!, counts.cols[x]!);
        cand.push({ idx: i, conf: Math.abs(beliefs[i]!), tight });
      }
    }
    cand.sort((a, b) => a.conf - b.conf || a.tight - b.tight || a.idx - b.idx);
    const limit = Math.min(cand.length, 400);
    for (let j = 0; j < limit; j++) {
      if (Date.now() > deadline) return null;
      const i = cand[j]!.idx;
      const g2 = Uint8Array.from(grid);
      g2[i] = g2[i] === FILLED ? EMPTY : FILLED;
      if (!this.propagate(g2, [Math.floor(i / W), H + (i % W)])) continue;
      const found = this.search(g2, Math.min(deadline, Date.now() + 250));
      if (found && this.isComplete(found)) return found;
    }
    return null;
  }
}

/** Independent check that a completed grid satisfies every clue. */
function verify(p: Puzzle, grid: Uint8Array): boolean {
  const clueOf = (cells: number[]): number[] => {
    const out: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: number[]): boolean => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < p.height; y++) {
    const row: number[] = [];
    for (let x = 0; x < p.width; x++) row.push(grid[y * p.width + x]!);
    if (!same(clueOf(row), p.rows[y]!)) return false;
  }
  for (let x = 0; x < p.width; x++) {
    const col: number[] = [];
    for (let y = 0; y < p.height; y++) col.push(grid[y * p.width + x]!);
    if (!same(clueOf(col), p.cols[x]!)) return false;
  }
  return true;
}

function render(p: Puzzle, grid: Uint8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

interface WorkItem {
  id: string;
  puzzle: Puzzle;
  solver: Solver;
  grid: Uint8Array;
  /** Grid after the initial exact propagation; retries restart belief propagation from here. */
  baseGrid: Uint8Array;
  solved: boolean;
  seed: number;
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const started = Date.now();
  const globalDeadline = started + GLOBAL_BUDGET_MS;

  let ids: string[] = [];
  try {
    ids = readdirSync(inputDir).sort();
  } catch {
    return;
  }

  const items: WorkItem[] = [];
  const writeOut = (item: WorkItem): void => {
    const outDir = join(outputDir, item.id);
    mkdirSync(outDir, { recursive: true });
    writeFileSync(join(outDir, 'solution.txt'), render(item.puzzle, item.grid));
  };

  // Load everything, write a format-valid fallback, and propagate.
  for (const id of ids) {
    try {
      const puzzle = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
      const solver = new Solver(puzzle);
      const grid = new Uint8Array(puzzle.width * puzzle.height);
      let seed = (puzzle.width * 1_000_003 + puzzle.height * 97) | 0;
      for (const c of puzzle.rows) for (const v of c) seed = (Math.imul(seed, 31) + v) | 0;
      const item: WorkItem = { id, puzzle, solver, grid, baseGrid: grid, solved: false, seed };
      items.push(item);
      writeOut(item);
      if (solver.propagate(grid)) {
        if (solver.isComplete(grid) && verify(puzzle, grid)) item.solved = true;
        writeOut(item);
      }
      item.baseGrid = Uint8Array.from(grid);
    } catch {
      // A broken instance must not take the others down with it.
    }
  }

  const remainingMs = (): number => globalDeadline - Date.now();

  // Pass A: depth-first search where propagation already got close.
  for (const item of items) {
    if (item.solved || remainingMs() <= 0) continue;
    const unk = item.solver.countUnknown(item.grid);
    if (unk === 0 || unk > DFS_UNKNOWN_LIMIT) continue;
    const unsolved = items.filter((it) => !it.solved).length;
    const budget = Math.max(200, Math.min(2_500, Math.floor(remainingMs() / Math.max(1, unsolved))));
    const found = item.solver.search(Uint8Array.from(item.grid), Date.now() + budget);
    if (found && item.solver.isComplete(found) && verify(item.puzzle, found)) {
      item.grid = found;
      item.solved = true;
      writeOut(item);
    }
  }

  // Pass B: belief propagation for the rest, sharing whatever time is left.
  // Pass C repeats it with fresh seeds while time remains, so no budget is wasted
  // when an early attempt gives up quickly.
  for (let attempt = 0; ; attempt++) {
    if (remainingMs() <= 800 || !items.some((it) => !it.solved)) break;
    for (const item of items) {
      if (item.solved || remainingMs() <= 0) continue;
      const unsolved = items.filter((it) => !it.solved).length;
      const budget = Math.max(500, Math.floor(remainingMs() / Math.max(1, unsolved)));
      const { grid, solved, beliefs } = item.solver.beliefPropagate(
        attempt === 0 ? item.grid : item.baseGrid,
        Date.now() + budget,
        item.seed + attempt * 7919,
        attempt === 0 ? 0 : 1.5,
      );
      if (item.solver.countUnknown(grid) < item.solver.countUnknown(item.grid)) {
        item.grid = grid;
        writeOut(item);
      }
      if (solved && verify(item.puzzle, grid)) {
        item.grid = grid;
        item.solved = true;
        writeOut(item);
        continue;
      }
      // Finish a nearly-complete grid with search if time remains.
      const unk = item.solver.countUnknown(item.grid);
      if (unk > 0 && unk <= DFS_UNKNOWN_LIMIT && remainingMs() > 300) {
        const left = items.filter((it) => !it.solved).length;
        const dfsBudget = Math.max(200, Math.min(3_000, Math.floor(remainingMs() / Math.max(1, left))));
        const found = item.solver.search(Uint8Array.from(item.grid), Date.now() + dfsBudget);
        if (found && item.solver.isComplete(found) && verify(item.puzzle, found)) {
          item.grid = found;
          item.solved = true;
          writeOut(item);
          continue;
        }
        // Search failed: the decimated grid may be unsatisfiable. Try flipping
        // its least confident fixed cells, finishing with search after each flip.
        if (remainingMs() > 500) {
          const repairBudget = Math.max(300, Math.min(5_000, Math.floor(remainingMs() / Math.max(1, left))));
          const repaired = item.solver.repairByFlipping(item.grid, beliefs, Date.now() + repairBudget);
          if (repaired && verify(item.puzzle, repaired)) {
            item.grid = repaired;
            item.solved = true;
            writeOut(item);
          }
        }
      }
    }
  }
}

main();

// Nonogram solver: exact line DP + propagation, belief-propagation-guided DFS
// with batch decimation, and a probing endgame. Work budget is counted in
// line-DP units (never wall clock), so two runs on the same input produce
// byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

type Puzzle = { w: number; h: number; rows: number[][]; cols: number[][] };

function parse(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number) as [number, number];
  const clue = (s: string) => {
    const t = s.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let r = 0; r < h; r++) rows.push(clue(lines[1 + r] ?? '0'));
  for (let c = 0; c < w; c++) cols.push(clue(lines[1 + h + c] ?? '0'));
  return { w, h, rows, cols };
}

// Line automaton: state (b, r) = inside block b having placed r filled cells
// of it (r = 0 means between blocks). Flattened with per-block offsets.
type Automaton = { ns: number; nextF: Int32Array; nextE: Int32Array; accept: Uint8Array; predF: Int32Array[]; predE: Int32Array[] };

function buildAutomaton(clue: number[]): Automaton {
  const K = clue.length;
  const off: number[] = [];
  let ns = 0;
  for (let b = 0; b < K; b++) { off.push(ns); ns += clue[b]! + 1; }
  const endState = ns; ns += 1;
  const nextF = new Int32Array(ns).fill(-1);
  const nextE = new Int32Array(ns).fill(-1);
  const accept = new Uint8Array(ns);
  for (let b = 0; b < K; b++) {
    for (let r = 0; r <= clue[b]!; r++) {
      const s = off[b]! + r;
      if (r < clue[b]!) nextF[s] = s + 1;
      if (r === 0) nextE[s] = s;
      else if (r === clue[b]) nextE[s] = b + 1 < K ? off[b + 1]! : endState;
    }
    if (b === K - 1) accept[off[b]! + clue[b]!] = 1;
  }
  nextE[endState] = endState;
  accept[endState] = 1;
  const predF: number[][] = Array.from({ length: ns }, () => []);
  const predE: number[][] = Array.from({ length: ns }, () => []);
  for (let s = 0; s < ns; s++) {
    if (nextF[s]! >= 0) predF[nextF[s]!]!.push(s);
    if (nextE[s]! >= 0) predE[nextE[s]!]!.push(s);
  }
  return { ns, nextF, nextE, accept, predF: predF.map((a) => Int32Array.from(a)), predE: predE.map((a) => Int32Array.from(a)) };
}

// Scratch buffers reused by every line DP (sized for the largest line).
const MAXN = 128;
const MAXNS = 256;
const fwdStamp = new Int32Array((MAXN + 1) * MAXNS);
const bwdStamp = new Int32Array((MAXN + 1) * MAXNS);
const fwdF = new Float64Array((MAXN + 1) * MAXNS);
const bwdF = new Float64Array((MAXN + 1) * MAXNS);
let stampId = 0;
const activeA = new Int32Array(MAXNS);
const activeB = new Int32Array(MAXNS);
const layerActive: Int32Array[] = [];
const layerCount = new Int32Array(MAXN + 1);
for (let i = 0; i <= MAXN; i++) layerActive.push(new Int32Array(MAXNS));

// Exact line solve: cells[0..n) are 0 unknown, 1 filled, 2 empty. Writes the
// result (forced cells filled in) into out[0..n). Returns false on contradiction.
function solveLine(a: Automaton, cells: Int8Array, n: number, out: Int8Array): boolean {
  const { ns, nextF, nextE, accept, predF, predE } = a;
  const id = ++stampId;
  // forward reachable
  layerActive[0]![0] = 0;
  layerCount[0] = 1;
  fwdStamp[0] = id;
  for (let i = 0; i < n; i++) {
    const cell = cells[i]!, base = i * ns, next = (i + 1) * ns;
    const cur = layerActive[i]!, cnt = layerCount[i]!;
    const nxt = layerActive[i + 1]!;
    let nc = 0;
    for (let k = 0; k < cnt; k++) {
      const s = cur[k]!;
      if (cell !== 1) { const t = nextE[s]!; if (t >= 0 && fwdStamp[next + t] !== id) { fwdStamp[next + t] = id; nxt[nc++] = t; } }
      if (cell !== 2) { const t = nextF[s]!; if (t >= 0 && fwdStamp[next + t] !== id) { fwdStamp[next + t] = id; nxt[nc++] = t; } }
    }
    layerCount[i + 1] = nc;
    if (nc === 0) return false;
  }
  // backward reachable from accept states at layer n
  let bc = 0;
  const bn = n * ns;
  for (let s = 0; s < ns; s++) if (accept[s] && fwdStamp[bn + s] === id) { bwdStamp[bn + s] = id; activeA[bc++] = s; }
  if (bc === 0) return false;
  for (let i = 0; i < n; i++) out[i] = cells[i]!;
  for (let i = n - 1; i >= 0; i--) {
    // evaluate cell i using fwd[i] and bwd[i+1] (already computed)
    if (cells[i] === 0) {
      let canF = false, canE = false;
      const base = i * ns, next = (i + 1) * ns;
      const cur = layerActive[i]!, cnt = layerCount[i]!;
      for (let k = 0; k < cnt; k++) {
        const s = cur[k]!;
        if (bwdStamp[base + s] !== id && i < n - 1) {
          // bwd[i][s] not yet computed for i<n-1 in this merged pass; use transition check instead
        }
        const te = nextE[s]!, tf = nextF[s]!;
        if (te >= 0 && bwdStamp[next + te] === id) canE = true;
        if (tf >= 0 && bwdStamp[next + tf] === id) canF = true;
        if (canF && canE) break;
      }
      if (!canF && !canE) return false;
      if (canF && !canE) out[i] = 1;
      else if (canE && !canF) out[i] = 2;
    }
    const cell = cells[i]!, base = i * ns;
    let nc = 0;
    for (let k = 0; k < bc; k++) {
      const t = activeA[k]!;
      if (cell !== 1) { const ps = predE[t]!; for (let j = 0; j < ps.length; j++) { const s = ps[j]!; if (bwdStamp[base + s] !== id) { bwdStamp[base + s] = id; activeB[nc++] = s; } } }
      if (cell !== 2) { const ps = predF[t]!; for (let j = 0; j < ps.length; j++) { const s = ps[j]!; if (bwdStamp[base + s] !== id) { bwdStamp[base + s] = id; activeB[nc++] = s; } } }
    }
    activeA.set(activeB.subarray(0, nc));
    bc = nc;
    if (bc === 0) return false;
  }
  return true;
}

// Weighted line DP with cavity log-odds u. Returns marginal log-odds per cell.
function lineBP(a: Automaton, cells: Int8Array, u: Float64Array, n: number): Float64Array | null {
  const { ns, nextF, nextE, accept } = a;
  const fwd = new Float64Array((n + 1) * ns);
  const bwd = new Float64Array((n + 1) * ns);
  const wf = new Float64Array(n), we = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    if (cells[i] === 1) { wf[i] = 1; we[i] = 0; }
    else if (cells[i] === 2) { wf[i] = 0; we[i] = 1; }
    else { const t = Math.max(-25, Math.min(25, u[i]!)); wf[i] = Math.exp(t); we[i] = 1; }
  }
  fwd[0] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * ns, next = (i + 1) * ns;
    let sum = 0;
    for (let s = 0; s < ns; s++) {
      const v = fwd[base + s]!;
      if (v === 0) continue;
      if (we[i]! > 0 && nextE[s]! >= 0) fwd[next + nextE[s]!] += v * we[i]!;
      if (wf[i]! > 0 && nextF[s]! >= 0) fwd[next + nextF[s]!] += v * wf[i]!;
    }
    for (let s = 0; s < ns; s++) sum += fwd[next + s]!;
    if (sum === 0) return null;
    for (let s = 0; s < ns; s++) fwd[next + s] /= sum;
  }
  for (let s = 0; s < ns; s++) if (accept[s]) bwd[n * ns + s] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * ns, next = (i + 1) * ns;
    let sum = 0;
    for (let s = 0; s < ns; s++) {
      let v = 0;
      if (we[i]! > 0 && nextE[s]! >= 0) v += we[i]! * bwd[next + nextE[s]!]!;
      if (wf[i]! > 0 && nextF[s]! >= 0) v += wf[i]! * bwd[next + nextF[s]!]!;
      bwd[base + s] = v;
      sum += v;
    }
    if (sum === 0) return null;
    for (let s = 0; s < ns; s++) bwd[base + s] /= sum;
  }
  const out = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    if (cells[i] === 1) { out[i] = 25; continue; }
    if (cells[i] === 2) { out[i] = -25; continue; }
    const base = i * ns, next = (i + 1) * ns;
    let pf = 0, pe = 0;
    for (let s = 0; s < ns; s++) {
      const v = fwd[base + s]!;
      if (v === 0) continue;
      if (nextE[s]! >= 0) pe += v * we[i]! * bwd[next + nextE[s]!]!;
      if (nextF[s]! >= 0) pf += v * wf[i]! * bwd[next + nextF[s]!]!;
    }
    if (pf === 0 && pe === 0) return null;
    out[i] = pf === 0 ? -25 : pe === 0 ? 25 : Math.log(pf / pe);
  }
  return out;
}


class Solver {
  p: Puzzle; autos: Automaton[]; work = 0; budget: number; nodes = 0; minUnk = Infinity;
  constructor(p: Puzzle, budget: number) {
    this.p = p; this.budget = budget;
    this.autos = [...p.rows, ...p.cols].map(buildAutomaton);
  }
  lineCells(g: Int8Array, l: number, buf: Int8Array): number {
    const { w, h } = this.p;
    if (l < h) { for (let i = 0; i < w; i++) buf[i] = g[l * w + i]!; return w; }
    const c = l - h;
    for (let i = 0; i < h; i++) buf[i] = g[i * w + c]!;
    return h;
  }
  propagate(g: Int8Array, seedLines: number[]): boolean {
    const { w, h } = this.p;
    const inQ = new Uint8Array(h + w);
    const q: number[] = [];
    for (const l of seedLines) if (!inQ[l]) { inQ[l] = 1; q.push(l); }
    const buf = new Int8Array(Math.max(w, h));
    const out = new Int8Array(Math.max(w, h));
    while (q.length) {
      if (this.work >= this.budget) return false;
      const l = q.pop()!;
      inQ[l] = 0;
      this.work++;
      const n = this.lineCells(g, l, buf);
      if (!solveLine(this.autos[l]!, buf, n, out)) return false;
      const isRow = l < h, idx = isRow ? l : l - h;
      for (let i = 0; i < n; i++) {
        const pos = isRow ? idx * w + i : i * w + idx;
        if (out[i] !== g[pos]) {
          g[pos] = out[i]!;
          const cross = isRow ? h + i : i;
          if (!inQ[cross]) { inQ[cross] = 1; q.push(cross); }
        }
      }
    }
    return true;
  }
  countUnknown(g: Int8Array): number { let c = 0; for (let i = 0; i < g.length; i++) if (g[i] === 0) c++; return c; }
  bpSweep(g: Int8Array, lo: Float64Array, contrib: Float64Array[]): number {
    const { w, h } = this.p;
    const buf = new Int8Array(Math.max(w, h));
    const u = new Float64Array(Math.max(w, h));
    let maxDelta = 0;
    for (let l = 0; l < h + w; l++) {
      if (this.work >= this.budget) return -1;
      this.work++;
      const n = this.lineCells(g, l, buf);
      const isRow = l < h, idx = isRow ? l : l - h;
      const cl = contrib[l]!;
      for (let i = 0; i < n; i++) { const pos = isRow ? idx * w + i : i * w + idx; u[i] = lo[pos]! - cl[i]!; }
      const m = lineBP(this.autos[l]!, buf.subarray(0, n) as Int8Array, u, n);
      if (!m) return -1;
      for (let i = 0; i < n; i++) {
        const pos = isRow ? idx * w + i : i * w + idx;
        if (g[pos] !== 0) continue;
        const nc = m[i]! - u[i]!;
        const damped = cl[i]! + 0.6 * (nc - cl[i]!);
        const d = Math.abs(damped - cl[i]!);
        if (d > maxDelta) maxDelta = d;
        lo[pos] += damped - cl[i]!;
        cl[i] = damped;
      }
    }
    return maxDelta;
  }
  dfs(g: Int8Array, lo: Float64Array, contrib: Float64Array[]): Int8Array | null {
    const { w, h } = this.p;
    const unk = this.countUnknown(g);
    if (unk === 0) return g;
    if (this.work >= this.budget) return null;
    if (unk < this.minUnk) this.minUnk = unk;
    this.nodes++;
    if (unk <= 500) {
      // Probing endgame: find forced cells by trying both values.
      for (;;) {
        const u2 = this.countUnknown(g);
        if (u2 === 0) return g;
        if (this.work >= this.budget) return null;
        const fixes: [number, number][] = [];
        let bCell = -1, bScore = -1;
        for (let i = 0; i < g.length; i++) {
          if (g[i] !== 0) continue;
          if (this.work >= this.budget) return null;
          const r = Math.floor(i / w), c = i % w;
          let contra = -1; const gains: number[] = [];
          for (const v of [1, 2]) {
            const g2 = new Int8Array(g); g2[i] = v;
            if (this.propagate(g2, [r, h + c])) gains.push(u2 - this.countUnknown(g2));
            else { gains.push(-1); contra = v; break; }
          }
          if (contra >= 0) fixes.push([i, contra === 1 ? 2 : 1]);
          else { const sc = gains[0]! * gains[1]! + gains[0]! + gains[1]!; if (sc > bScore) { bScore = sc; bCell = i; } }
        }
        if (fixes.length) {
          const seed: number[] = [];
          for (const [i, v] of fixes) { if (g[i] !== 0 && g[i] !== v) return null; g[i] = v; seed.push(Math.floor(i / w), h + (i % w)); }
          if (!this.propagate(g, seed)) return null;
          continue;
        }
        if (bCell < 0) return g;
        const r = Math.floor(bCell / w), c = bCell % w;
        for (const v of [1, 2]) {
          const g2 = new Int8Array(g); g2[bCell] = v;
          if (this.propagate(g2, [r, h + c])) {
            const res = this.dfs(g2, new Float64Array(lo), contrib.map((a) => new Float64Array(a)));
            if (res) return res;
          }
          if (this.work >= this.budget) return null;
        }
        return null;
      }
    }
    for (let sweep = 0; sweep < 12; sweep++) {
      const d = this.bpSweep(g, lo, contrib);
      if (d < 0) return null;
      if (d < 0.05) break;
    }
    if (this.countUnknown(g) === 0) return g;
    // Batch-fix extremely polarized cells, with adaptive thresholds as fallback.
    for (const T of [25, 40, 60, 100]) {
      if (this.work >= this.budget) return null;
      const seed: number[] = [];
      const cells: [number, number][] = [];
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== 0) continue;
        if (lo[i]! >= T) cells.push([i, 1]);
        else if (lo[i]! <= -T) cells.push([i, 2]);
      }
      if (!cells.length) continue;
      const g2 = new Int8Array(g);
      for (const [i, v] of cells) { g2[i] = v; seed.push(Math.floor(i / w), h + (i % w)); }
      if (this.propagate(g2, seed)) {
        const res = this.dfs(g2, new Float64Array(lo), contrib.map((a) => new Float64Array(a)));
        if (res) return res;
        break; // subtree failed: fall through to single-cell branching
      }
      if (this.work >= this.budget) return null;
    }
    // Branch on the single most polarized cell.
    let cell = -1, best = -1;
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== 0) continue;
      const s = Math.abs(lo[i]!);
      if (s > best) { best = s; cell = i; }
    }
    if (cell < 0) return g;
    const r = Math.floor(cell / w), c = cell % w;
    const order = lo[cell]! >= 0 ? [1, 2] : [2, 1];
    for (const v of order) {
      const g2 = new Int8Array(g);
      g2[cell] = v;
      if (this.propagate(g2, [r, h + c])) {
        const res = this.dfs(g2, new Float64Array(lo), contrib.map((a) => new Float64Array(a)));
        if (res) return res;
      }
      if (this.work >= this.budget) return null;
    }
    return null;
  }
  solve(): Int8Array {
    const { w, h } = this.p;
    const g = new Int8Array(w * h);
    const all: number[] = [];
    for (let i = 0; i < h + w; i++) all.push(i);
    if (!this.propagate(g, all)) return g;
    const lo = new Float64Array(w * h);
    const contrib: Float64Array[] = [];
    for (let l = 0; l < h + w; l++) contrib.push(new Float64Array(l < h ? w : h));
    return this.dfs(g, lo, contrib) ?? g;
  }
}

function toText(g: Int8Array, w: number, h: number): string {
  const lines: string[] = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += g[r * w + c] === 1 ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const TOTAL_WORK = 1200000; // line-DP units across the whole set
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
const order = [...puzzles].sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
let remainingWork = TOTAL_WORK;
let remainingArea = order.reduce((s, x) => s + x.p.w * x.p.h, 0);
const results = new Map<string, string>();
for (const { id, p } of order) {
  const area = p.w * p.h;
  const budget = Math.max(20000, Math.floor((remainingWork * area) / Math.max(1, remainingArea)));
  const solver = new Solver(p, budget);
  let text: string;
  try {
    text = toText(solver.solve(), p.w, p.h);
  } catch {
    text = toText(new Int8Array(p.w * p.h), p.w, p.h);
  }
  results.set(id, text);
  remainingWork -= Math.min(solver.work, budget);
  remainingArea -= area;
  if (remainingWork < 20000) remainingWork = 20000;
}
for (const id of ids) {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), results.get(id)!);
}

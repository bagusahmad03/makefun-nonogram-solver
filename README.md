# Nonogram Solver

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/bagusahmad03/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/bagusahmad03/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Entry for the make.fun bounty [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202) (program/v1). The entrypoint is `main.ts` at the repository root: it reads every `<id>/puzzle.txt` under `MAKEFUN_INPUT_DIR` (default `/input`) and writes `<id>/solution.txt` under `MAKEFUN_OUTPUT_DIR` (default `/output`), one line of `#` / `.` per row.

## Approach

Three cooperating methods, all deterministic (fixed tie-breaking and seeded restarts):

1. **Exact line solving + propagation.** Each row and column is solved with a forward/backward dynamic program over (position, clue index, current run length) that accounts for every placement of the clue blocks consistent with the cells already known. A cell that is filled (or empty) in all placements is forced; a line with no placement is a contradiction. Forced cells are written back and perpendicular lines re-solved to a fixed point.
2. **Depth-first search** for puzzles propagation nearly finishes: branch on the most constrained line's placements when it has only a few left, otherwise on the unknown cell whose row and column have the fewest placements, re-propagating at every node.
3. **Belief propagation with decimation** for large puzzles, where line logic alone determines almost nothing (the generator plants a random grid, so clues stay loose until the grid is nearly full). Rows and columns are factors in a factor graph; each factor sends every cell a log-odds message computed by the same automaton DP weighted by the messages arriving from the other dimension. After the messages settle, the most confident cells are fixed, exact propagation runs, and the cycle repeats. Contradictions trigger restarts with seeded message noise and varied damping/batch parameters, and a nearly-complete grid is handed to exact search to finish.

A global internal deadline (52 s of the harness's 60 s wall budget) is shared across instances: small puzzles are finished first, the remaining time is split between the large ones, and a format-valid grid is written for every instance before any search starts, so every instance is always answered.

## Practice results

Scored locally with the kit's official scorer (`program/scorer/score.ts`) on the practice set:

- **Score: 900,000 / 1,000,000** (gate passed, 10/10 answered)
- 9 of 10 practice instances solved exactly, including the largest ones at 65×69 and 65×68; one 60×67 instance remained unsolved within the time budget
- Runtime: ~52 s (the solver spends its full internal budget retrying the one unsolved instance; solved instances finish much earlier)

Robustness checks on self-generated puzzles (random grids with known solutions, plus edge cases): 12/12 solved, including 1×1, all-empty, all-filled, checkerboard, non-square 30×12, and 70×70 at 50% density. Repeated runs on the same input produce identical output.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Requires Node 22+ (runs the TypeScript entrypoint directly). No dependencies.

## License

MIT. See [LICENSE](LICENSE).

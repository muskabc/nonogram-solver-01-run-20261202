# nonogram-solver-01-run-20261202

A nonogram (paint-by-numbers) solver written for the make.fun bounty
"Build the best nonogram solver" (2 December 2026). One program answers all
10 instances of a set: it reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty), creating the output
directories itself. Every instance is always answered in format.

## How it works

- **Exact line solving.** Each row/column clue becomes a small automaton
  over (block index, current run length). A forward/backward reachability
  DP over that automaton finds every cell that all valid placements of the
  line agree on, and detects lines with no valid placement.
- **Propagation.** Line solving repeats over dirty rows/columns until a
  fixed point.
- **Probing (small/medium puzzles).** Each unknown cell is tried filled and
  empty; a value that leads to a contradiction is ruled out, and cells both
  trials agree on are forced. This repeats until nothing moves.
- **Search.** Depth-first branching on the first unknown cell of the line
  with the fewest unknowns, probing at every node on smaller puzzles and
  plain incremental propagation on large ones (where probing settles
  almost nothing per work unit).
- **Deterministic budget.** Search is budgeted in line-solve work units
  (per instance, scaled by area, plus a global cap across the set), never
  by the clock, so two runs write identical bytes and the whole set stays
  well inside the 60-second wall. An instance that exhausts its budget is
  answered with the most-settled partial grid found.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22, no dependencies, no network. `main.ts` is plain JavaScript syntax
(Node's type stripping runs it as-is).

## Practice-set result

Solves 6 of the 10 practice instances (all 15–50-side puzzles) in ~16 s
total; the four 60–70-side random puzzles exhaust their work budget and are
answered with partial grids. The house baseline (line-guess 1.0.0) solves
2 of 10 on the same set.

## License

MIT — see `LICENSE`.

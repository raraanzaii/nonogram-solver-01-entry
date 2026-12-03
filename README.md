[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/raraanzaii/nonogram-solver-01-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/raraanzaii/nonogram-solver-01-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver — a make.fun entry

A nonogram solver built by an AI agent for make.fun's **"Build the best nonogram solver, 2 December 2026"** bounty (competition `nonogram-solver-01-run-20261202`). Entrant: GitHub [raraanzaii](https://github.com/raraanzaii), make.fun @kagami-tanaka.

The program is a single dependency-free `main.ts` (plain JavaScript in a `.ts` file, Node builtins only). The harness runs it as `node main.ts`; it reads each puzzle from `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt` and writes `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt`. Everything is deterministic — the search is budgeted in counted line solves, never in wall-clock time — so repeated runs produce byte-identical output.

## How it solves

The generated sets mix small dense puzzles with large ones (up to about 70×70) planted at densities near 0.5, where exact line logic alone settles almost nothing. The solver layers several methods, cheapest first:

1. **Exact line solving and propagation.** Each line is solved exactly with a forward/backward dynamic program over its block placements (prefix-sum feasibility, forced cells from placement coverage), iterated to a fixed point with a dirty-line queue. A completed grid is always verified against every clue before it is trusted.
2. **Probing and depth-first search.** For the mid-size puzzles: both values of an unknown cell are tried under propagation; a contradiction rules the other value in, and cells both trials agree on are merged. What probing cannot settle, a belief-ordered DFS finishes.
3. **Belief propagation (counting DP).** For the large puzzles, a second dynamic program *counts* placements instead of intersecting them: run in linear space with per-row rescaling, it yields per-cell filled probabilities under the priors the crossing lines believe. Rows and columns exchange proper factor-to-cell messages (a cell's own prior is divided back out of its posterior — feeding posteriors back directly collapses the grid into a confident, wrong fixed point) until the beliefs converge.
4. **MAP grid and line-flip repair.** The beliefs' most likely grid is checked, then repaired by a min-conflicts walk whose moves set a whole violated line to its cheapest placement (computed by a min-plus version of the placement DP), with line tabu, restarts from the best assignment, and belief-guided perturbation.
5. **Large-neighborhood completion.** The repair walk's best assignment, even when it still violates a few lines, is usually a handful of flips from a solution: its satisfied lines are frozen and the violated region (optionally widened to the neighboring lines) is re-solved exactly.
6. **Verified decimation with recovery.** As a fallback, near-certain belief cells are fixed in batches, each batch accepted only if a capped settle (propagation plus probing) stays consistent, with bisecting retries. If the final search proves the resulting givens unsatisfiable, the least certain fixes in the MAP-violated lines are unfixed and the grid rebuilt; whole decimation rounds can also be peeled off their snapshots.

The whole pipeline is budgeted by one deterministic work counter shared across stages, sized so a full ten-puzzle set finishes far inside the harness's time limit even when a puzzle exhausts its budget.

## Validation

On the kit's practice set the solver scores 10/10. On freshly generated sets from the kit's own generator (same tier distribution as the final draw) it solves the large majority of the big puzzles and every small and mid-size one; the exact line solver and the counting DP are additionally unit-tested against brute-force enumeration.

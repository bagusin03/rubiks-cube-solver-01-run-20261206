[![rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/bagusin03/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/bagusin03/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

# Rubik's Cube solver

Entry for the [make.fun bounty "Build the best Rubik's Cube solver, 6 December 2026"](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206).

A from-scratch implementation of Kociemba's two-phase algorithm in a single
`main.ts` (Node 22, stdlib only, no network, no clock, no randomness).

## How it works

- **Phase 1** reaches the subgroup `H = <U,D,R2,F2,L2,B2>` (twist = 0,
  flip = 0, slice edges in the middle layer), guided by pruning tables.
- **Phase 2** solves inside `H`, guided by pruning tables.
- **Search**: iterative-deepening DFS in both phases with a deterministic
  fixed **node budget** (never the wall clock), keeping the shortest
  solution found until the budget is spent.
- **Orientations**: each cube is tried with 3 UD axes (UD, FB, RL) and via
  its inverse — 3,000,000 nodes per attempt, best solution wins.
- **Coordinates**: twist 2187, flip 2048, FRtoBR 11880, URFtoDLF 20160,
  URtoUL 1320, UBtoDF 1320, URtoDF 20160, slice permutation 24, corner
  parity 2. All move and pruning tables are built at startup by BFS
  (~1.5 s). The whole repository is one file plus this README.

## Verified locally

| Check | Result |
| --- | --- |
| Practice set score (`grade-local --driver process`) | **7,008,000** (house baseline 585,405; dev rank-50 bar 667,388) |
| Practice solutions | 10/10 solved, 16–20 moves (par 14–16) |
| Two executions | byte-identical outputs |
| Wall time per execution | ~12 s local (limit 60 s) |
| Random sets (3 × 10 fresh cubes) | 7,371,000 / 7,486,000 / 7,436,000, 10/10 solved each, byte-identical reruns |

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/cube.txt`, writes `/output/<id>/solution.txt` for every
instance in one run.

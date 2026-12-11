-- Prove2me | solution 1 for SchurWeylQmc.kn_robin_hood_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:07:52.858573+00:00
-- url     : https://prove2.me/submissions/430bc2b9-b75e-4180-9a82-3a923ccd37da

import Mathlib.Tactic

theorem solution (li lj i j : Int) (hgap : li ≥ lj + 2) (hij : j > i) :
    (li * li - (2 * i - 1) * li + lj * lj - (2 * j - 1) * lj)
      - ((li - 1) * (li - 1) - (2 * i - 1) * (li - 1) + (lj + 1) * (lj + 1) - (2 * j - 1) * (lj + 1))
      = 2 * (li - lj - 1) + 2 * (j - i) ∧
    2 * (li - lj - 1) + 2 * (j - i) ≥ 4 := by
  constructor
  · ring
  · omega

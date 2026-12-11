-- Prove2me | solution 2 for SchurWeylQmc.kn_robin_hood_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:10:24.67123+00:00
-- url     : https://prove2.me/submissions/bffdd005-14c2-46c4-b520-1f3d041fbe4b

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (li lj i j : Int) (hgap : li ≥ lj + 2) (hij : j > i) :
    (li * li - (2 * i - 1) * li + lj * lj - (2 * j - 1) * lj)
      - ((li - 1) * (li - 1) - (2 * i - 1) * (li - 1) + (lj + 1) * (lj + 1) - (2 * j - 1) * (lj + 1))
      = 2 * (li - lj - 1) + 2 * (j - i) ∧
    2 * (li - lj - 1) + 2 * (j - i) ≥ 4 := by
  constructor
  · grind
  · omega

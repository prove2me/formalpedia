-- Prove2me | solution 2 for ModPHammingCapacity.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:53:54.558498+00:00
-- url     : https://prove2.me/submissions/a345a373-71ea-46b7-8e65-12c88947c7e0

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
      have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hneg hneg)

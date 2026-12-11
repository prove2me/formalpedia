-- Prove2me | solution 1 for TapeMulV2.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:00:40.581657+00:00
-- url     : https://prove2.me/submissions/cadea8aa-186e-4e84-be23-f970b46fce5d

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
      exact Int.natCast_nonneg (n * n)
  | negSucc n =>
      show 0 ≤ Int.negSucc n * Int.negSucc n
      rw [Int.negSucc_mul_negSucc]
      exact Int.natCast_nonneg ((n + 1) * (n + 1))

-- Prove2me | solution 1 for CondExpCurvatureJump.reflection_pair_three_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:28:39.345016+00:00
-- url     : https://prove2.me/submissions/96184266-0182-465e-b308-07ee69cdd995

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

private theorem sqn (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem solution (A1 A2 B1 B2 : Int) :
    0 ≤ 2 * ((A1 + A2) * (A1 + A2)) + (B1 - A1) * (B1 - A1) + (B2 - A2) * (B2 - A2) := by
  have h1 := sqn (A1 + A2)
  have h2 := sqn (B1 - A1)
  have h3 := sqn (B2 - A2)
  omega

-- Prove2me | solution 1 for CoadjointFlagSync.rigidity_uniqueness_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:51:07.610374+00:00
-- url     : https://prove2.me/submissions/1b5d5585-5e42-4622-af93-84c667247302

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 w12 w13 w23 : Int)
    (hD1 : 0 < D1) (hD2 : 0 < D2)
    (h12 : 0 ≤ -4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)))
    (h23 : 0 ≤ -4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13))) :
    w12 = w13 ∧ w13 = w23 := by
  have hp : 0 < 4 * D2 * (D1 + D2) := by positivity
  have hq : 0 < 4 * D1 * (D1 + D2) := by positivity
  have e1 : (w13 - w23) * (w13 - w23) = 0 := by
    have : 0 ≤ (w13 - w23) * (w13 - w23) := mul_self_nonneg _
    by_contra hne
    have hpos : 0 < (w13 - w23) * (w13 - w23) := lt_of_le_of_ne this (Ne.symm hne)
    nlinarith [mul_pos hp hpos]
  have e2 : (w12 - w13) * (w12 - w13) = 0 := by
    have : 0 ≤ (w12 - w13) * (w12 - w13) := mul_self_nonneg _
    by_contra hne
    have hpos : 0 < (w12 - w13) * (w12 - w13) := lt_of_le_of_ne this (Ne.symm hne)
    nlinarith [mul_pos hq hpos]
  have := mul_self_eq_zero.mp e1
  have := mul_self_eq_zero.mp e2
  constructor <;> omega

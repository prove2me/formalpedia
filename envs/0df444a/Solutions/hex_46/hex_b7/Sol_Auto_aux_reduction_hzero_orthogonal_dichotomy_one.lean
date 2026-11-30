-- Prove2me | solution 1 for Auto.aux_reduction_hzero_orthogonal_dichotomy_one
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:42:38.063454+00:00
-- url     : https://prove2.me/submissions/8da1274e-137c-4076-a7bf-77493823c133

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(w0 w1 : ℝ) :
    |w0 - w1| ≤ (2 * Real.sqrt 2) * |Real.sqrt 2 * w1| ∨
      |Real.sqrt 2 * w0| ≤ (2 * Real.sqrt 2) * |w0 + w1| := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [abs_mul, abs_mul, abs_of_nonneg hs0]
  rcases le_or_gt (|w0 - w1|) (4 * |w1|) with h | h
  · left; nlinarith [abs_nonneg w1]
  · right
    have t1 : |w0| - |w1| ≤ |w0 + w1| := by
      have := abs_sub_abs_le_abs_sub w0 (-w1); simpa using this
    have t2 : |w0 - w1| ≤ |w0| + |w1| := abs_sub w0 w1
    have hw0 := abs_nonneg w0
    have hw1 := abs_nonneg w1
    have : |w0| ≤ 2 * |w0 + w1| := by linarith
    nlinarith

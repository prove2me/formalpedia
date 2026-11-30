-- Prove2me | solution 1 for Auto.aux_reduction_mixed_dichotomy_swap
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:56.250655+00:00
-- url     : https://prove2.me/submissions/739dc9a9-a8e2-49a9-ac90-19eb3bada709

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(w0 w1 : ℝ) :
    |Real.sqrt 2 * w0| ≤ 3 * |w0 + w1| ∨
      |w0 - w1| ≤ 3 * |w1| := by
  rcases le_or_gt (|w0 - w1|) (3 * |w1|) with h | h
  · right; exact h
  · left
    have hs : Real.sqrt 2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [abs_mul, abs_of_nonneg hs0]
    have t1 : |w0| - |w1| ≤ |w0 + w1| := by
      have := abs_sub_abs_le_abs_sub w0 (-w1); simpa using this
    have t2 : |w0 - w1| ≤ |w0| + |w1| := abs_sub w0 w1
    have hw0 := abs_nonneg w0
    nlinarith

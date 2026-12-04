-- Prove2me | solution 2 for LefebvreLemmas.ineq_integral_sin_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:43.4971+00:00
-- url     : https://prove2.me/submissions/31a8e7a4-1f8c-42e9-aa7a-8437bc3246b4

import Mathlib

set_option autoImplicit false

theorem solution : ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 3 = 4 / 3 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => -Real.cos x + Real.cos x ^ 3 / 3) (Real.sin x ^ 3) x := by
    intro x _
    have := (Real.hasDerivAt_cos x).neg.add (((Real.hasDerivAt_cos x).pow 3).div_const 3)
    refine this.congr_deriv ?_
    have hs := Real.sin_sq_add_cos_sq x
    push_cast
    linear_combination (-(Real.sin x)) * hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

-- Prove2me | solution 2 for LefebvreLemmas.ineq_integral_exp_mul_sin
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:39.154849+00:00
-- url     : https://prove2.me/submissions/1be40431-fecc-4ab5-a856-c069815bc921

import Mathlib

set_option autoImplicit false

theorem solution :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp x * Real.sin x = (Real.exp (Real.pi / 2) + 1) / 2 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x => Real.exp x * (Real.sin x - Real.cos x) / 2)
        (Real.exp x * Real.sin x) x := by
    intro x _
    have := ((Real.hasDerivAt_exp x).mul
      ((Real.hasDerivAt_sin x).sub (Real.hasDerivAt_cos x))).div_const 2
    exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

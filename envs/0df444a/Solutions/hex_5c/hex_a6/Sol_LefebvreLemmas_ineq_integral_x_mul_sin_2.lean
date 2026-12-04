-- Prove2me | solution 2 for LefebvreLemmas.ineq_integral_x_mul_sin
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:12.965319+00:00
-- url     : https://prove2.me/submissions/38914f37-3a8b-463d-b616-2a1d260fd84e

import Mathlib

set_option autoImplicit false

theorem solution : ∫ x in (0 : ℝ)..Real.pi, x * Real.sin x = Real.pi := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => Real.sin x - x * Real.cos x) (x * Real.sin x) x := by
    intro x _
    have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

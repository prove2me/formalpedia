-- Prove2me | solution 1 for MindUploadingTheory.exponential_covariance_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:46:02.160509+00:00
-- url     : https://prove2.me/submissions/618fa09c-2a57-4da6-bed8-215e9d2d15cb

import Mathlib
open intervalIntegral in
theorem solution (v a T : ℝ)
    (hv : 0 ≤ v) (ha : 0 < a) (hT : 0 ≤ T) :
    2 * (∫ s in (0:ℝ)..T, (T-s)*v*Real.exp (-a*s)) =
      2*v*(T/a - (1-Real.exp (-a*T))/a^2) := by
  have ha' : a ≠ 0 := ha.ne'
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun s : ℝ => v * ((T - s) * (-(1/a)) * Real.exp (-a*s) + (1/a^2) * Real.exp (-a*s))) ((T-s)*v*Real.exp (-a*s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-a*s)) (Real.exp (-a*s) * (-a)) s := by
      have := (hasDerivAt_id s).const_mul (-a)
      simpa using this.exp
    have h2 : HasDerivAt (fun s : ℝ => (T - s) * (-(1/a))) (-1 * (-(1/a))) s := by
      have := ((hasDerivAt_id s).const_sub T).mul_const (-(1/a))
      simpa using this
    have h3 := ((h2.mul h1).add (h1.const_mul (1/a^2))).const_mul v
    refine h3.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
    field_simp
    ring
  · apply Continuous.intervalIntegrable; fun_prop

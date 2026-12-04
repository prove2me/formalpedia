-- Prove2me | solution 2 for LefebvreLemmas.ineq_integral_x_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:10.905077+00:00
-- url     : https://prove2.me/submissions/d0793ba3-4f44-4d7d-b662-a9a3534f7cb3

import Mathlib

set_option autoImplicit false

theorem solution :
    ∫ x in (1 : ℝ)..Real.exp 1, x * Real.log x = (Real.exp 1 ^ 2 + 1) / 4 := by
  have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h : ∀ x ∈ Set.uIcc (1 : ℝ) (Real.exp 1),
      HasDerivAt (fun x => x ^ 2 * Real.log x / 2 - x ^ 2 / 4) (x * Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le he] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx0)).div_const 2).sub
      ((hasDerivAt_pow 2 x).div_const 4)
    exact this.congr_deriv (by rw [sq, mul_inv_cancel_right₀ hx0]; ring)
  have hint : IntervalIntegrable (fun x => x * Real.log x) MeasureTheory.volume 1 (Real.exp 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_id
    apply Real.continuousOn_log.mono
    intro x hx
    rw [Set.uIcc_of_le he] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint]
  simp
  ring

-- Prove2me | solution 1 for Noba2021.Bridges.fullMomentImaginaryBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:50.354457+00:00
-- url     : https://prove2.me/submissions/4bfeacd0-356a-4ac0-94e9-e586582b5682

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (h : Integrable (fun z : ℝ => |z|) μ) (γ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      |γ*t + ∫ z, Real.sin (t*z) - (if |z| < 1 then t*z else 0) ∂μ| ≤ B* |t| := by
  let C := ∫ z : ℝ, |z| ∂μ
  have hc : 0 ≤ C := integral_nonneg abs_nonneg
  refine ⟨|γ| + 2*C,by positivity,?_⟩
  intro t
  have hg (z : ℝ) : |Real.sin (t*z) - (if |z| < 1 then t*z else 0)| ≤ 2* |t| * |z| := by
    have hh : |Real.sin (t*z)| ≤ |t| * |z| := by rw [← abs_mul]; exact Real.abs_sin_le_abs
    by_cases hz : |z| < 1
    · simp only [if_pos hz]
      have hp : |Real.sin (t*z) - t*z| ≤ |Real.sin (t*z)| + |t*z| :=
        by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Real.sin (t*z)) (-(t*z))
      rw [abs_mul] at hp
      linarith
    · simp only [if_neg hz,sub_zero]
      exact hh.trans (by nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg z)])
  have hI : Integrable (fun z : ℝ => 2* |t| * |z|) μ := h.const_mul _
  have j := norm_integral_le_of_norm_le (f := fun z : ℝ => Real.sin (t*z) - (if |z| < 1 then t*z else 0)) hI (Eventually.of_forall (fun z => by
    simpa only [Real.norm_eq_abs] using hg z))
  rw [Real.norm_eq_abs,integral_const_mul] at j
  change _ ≤ (2* |t|)*C at j
  apply (abs_add_le ..).trans
  rw [abs_mul]
  linarith

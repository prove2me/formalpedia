-- Prove2me | solution 2 for norm_exp_mul_I_sub_exp_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:57.450192+00:00
-- url     : https://prove2.me/submissions/27493063-aaab-43b2-b6a6-8c262901280c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_44.hex_fb.Thm_norm_exp_mul_I_sub_sq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
theorem _root_.solution (a b : ℝ) :
    ‖exp (a * I) - exp (b * I)‖ = ‖exp ((b - a : ℝ) * I) - 1‖ := by
  have h1 := norm_exp_mul_I_sub_sq a b
  have h2 := norm_exp_mul_I_sub_sq (b - a) 0
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h2
  have h3 : Real.cos (b - a) = Real.cos (a - b) := by rw [← Real.cos_neg, neg_sub]
  rw [h3, ← h1] at h2
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

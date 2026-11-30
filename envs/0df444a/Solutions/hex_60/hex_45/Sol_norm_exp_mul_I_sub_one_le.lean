-- Prove2me | solution 1 for norm_exp_mul_I_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:56.685142+00:00
-- url     : https://prove2.me/submissions/c6dbb2ce-0c74-4d27-8085-2131439e743f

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
theorem _root_.solution {δ : ℝ} (hδ : 0 ≤ δ) : ‖exp (δ * I) - 1‖ ≤ δ := by
  have h := norm_exp_mul_I_sub_sq δ 0
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h
  have hc := Real.one_sub_sq_div_two_le_cos (x := δ)
  by_contra hcon
  push_neg at hcon
  nlinarith [norm_nonneg (exp (δ * I) - 1)]

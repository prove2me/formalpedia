-- Prove2me | solution 2 for star_real_smul_opX_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:42.399752+00:00
-- url     : https://prove2.me/submissions/b0801eb1-d6fe-4505-a260-711f6503a24a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ec.hex_5b.Thm_star_opX
public import Theorems.hex_42.hex_c6.Thm_star_opY

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
theorem _root_.solution (k a b : ℝ) :
    star ((a : ℂ) • opX k + (b : ℂ) • opY k) = -((a : ℂ) • opX k + (b : ℂ) • opY k) := by
  rw [ContinuousLinearMap.star_eq_adjoint, map_add,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    star_smul, star_smul, star_opX, star_opY]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_neg, neg_add]

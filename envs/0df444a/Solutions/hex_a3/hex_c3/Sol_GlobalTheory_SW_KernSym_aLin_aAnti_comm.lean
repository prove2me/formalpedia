-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.aLin_aAnti_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:33.987135+00:00
-- url     : https://prove2.me/submissions/109b2fc2-bde9-4826-8666-4ebb9a553117

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_84.hex_77.Thm_GlobalTheory_SW_KernSym_det_cj
import Theorems.hex_2e.hex_9e.Thm_GlobalTheory_SW_KernSym_mix_mul
import Theorems.hex_dc.hex_16.Thm_GlobalTheory_SW_KernSym_aLin_eq
import Theorems.hex_f3.hex_69.Thm_GlobalTheory_SW_KernSym_aAnti_eq
import Theorems.hex_bc.hex_8a.Thm_GlobalTheory_SW_KernSym_det_map_Gm
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
variable {X}
namespace GlobalTheory.SW.KernSym
theorem _root_.solution {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom) (τ : X.Ψ) :
    aLin X x₁ x₂ τ * (X.Gm.map τ.1)ᵀ⁻¹ * (aAnti X x₁ x₂ τ)ᵀ * -sgnM X =
      -sgnM X * (aLin X x₁ x₂ τ * (X.Gm.map τ.1)ᵀ⁻¹ * (aAnti X x₁ x₂ τ)ᵀ) := by
  have uG : IsUnit (X.Gm.map τ.1).det := isUnit_iff_ne_zero.2 (det_map_Gm X τ)
  have uG' : IsUnit (X.Gm.map τ.1)ᵀ.det := by rwa [det_transpose]
  have u₁ : IsUnit (mat x₁ τ)ᵀ.det := isUnit_iff_ne_zero.2 (by rw [det_transpose]; exact (h₁ τ).1)
  have u₂ : IsUnit (cj (mat x₂ τ)).det :=
    isUnit_iff_ne_zero.2 (by rw [det_cj]; exact (map_ne_zero _).2 (h₂ τ).1)
  have e (N : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) :
      (N * (aAnti X x₁ x₂ τ)ᵀ) a b = (aAnti X x₁ x₂ τ * Nᵀ) b a := by
    rw [← transpose_apply (aAnti X x₁ x₂ τ * Nᵀ), transpose_mul, transpose_transpose]
  ext a b
  rw [Matrix.mul_neg, Matrix.neg_mul, neg_apply, neg_apply, sgnM, mul_diagonal, diagonal_mul,
    aLin_eq, mix_mul, mix_mul, mul_nonsing_inv_cancel_right _ _ uG', mix, of_apply, e, e,
    aAnti_eq, mix_mul, mix_mul, transpose_transpose, nonsing_inv_mul _ u₂, transpose_mul,
    transpose_nonsing_inv, transpose_nonsing_inv, transpose_transpose, Matrix.mul_assoc _ (X.Gm.map τ.1) (_ * _),
    mul_nonsing_inv_cancel_left _ _ uG, mul_nonsing_inv _ u₁]
  simp only [mix, of_apply, sgn]
  split_ifs with ha hb hb
  · exact congrArg _ (mul_comm _ _)
  · rw [one_apply_ne (by rintro rfl; exact hb ha)]; simp
  · rw [one_apply_ne (by rintro rfl; exact ha hb)]; simp
  · exact congrArg _ (mul_comm _ _)
end GlobalTheory.SW.KernSym

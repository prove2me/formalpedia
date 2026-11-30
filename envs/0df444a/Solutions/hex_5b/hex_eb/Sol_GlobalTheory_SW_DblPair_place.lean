-- Prove2me | solution 1 for GlobalTheory.SW.DblPair.place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:04.208295+00:00
-- url     : https://prove2.me/submissions/44c742ac-eb41-40fe-9a95-adf540e17820

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Theorems.hex_9c.hex_66.Thm_GlobalTheory_SW_DblPair_cplx
import Theorems.hex_86.hex_5f.Thm_GlobalTheory_SW_DblPair_kappa_ne
import Theorems.hex_d6.hex_80.Thm_GlobalTheory_SW_DblPair_cc_kappa
import Theorems.hex_ef.hex_4e.Thm_GlobalTheory_SW_DblPair_ccT_Gm
import Theorems.hex_a8.hex_72.Thm_GlobalTheory_SW_DblPair_un_mat
import Theorems.hex_33.hex_2c.Thm_GlobalTheory_SW_DblPair_iota_eq
import Theorems.hex_89.hex_c7.Thm_GlobalTheory_SW_DblPair_prj_sq
import Theorems.hex_eb.hex_48.Thm_GlobalTheory_SW_DblPair_aLin_eq
import Theorems.hex_19.hex_9f.Thm_GlobalTheory_SW_DblPair_aAnti_eq
import Theorems.hex_54.hex_dc.Thm_GlobalTheory_SW_DblPair_sgn_eq
import Theorems.hex_67.hex_06.Thm_GlobalTheory_SW_HAct_emb_cc
import Theorems.hex_17.hex_72.Thm_GlobalTheory_SW_HAct_map_ccT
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.SW.DblPair
theorem _root_.solution {γ₁ γ₂ : GL (Fin r) E} (h₁ : IsUn X γ₁) (h₂ : IsUn X γ₂) {x₁ x₂ : Frame X.Ψ r}
    (hx₁ : x₁ ∈ X.dom) (hx₂ : x₂ ∈ X.dom) (τ : X.Ψ) (hL : (aLin X x₁ x₂ τ).det ≠ 0)
    (hA : (aAnti X x₁ x₂ τ).det ≠ 0) :
    ∃ M M' : Matrix (Fin r) (Fin r) ℂ, aLin X (lact γ₁ x₁) (lact γ₂ x₂) τ = aLin X x₁ x₂ τ * M ∧
      aAnti X (lact γ₁ x₁) (lact γ₂ x₂) τ = aAnti X x₁ x₂ τ * M' ∧
      X.Gm.map τ.1 * hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ = Mᵀ * X.Gm.map τ.1 ∧
      hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ * X.Gm.map τ.1 = X.Gm.map τ.1 * M' ∧
      (iota X γ₁ γ₂).toBlocks₁₁.map τ.1 * dblZ X x₁ x₂ τ + (iota X γ₁ γ₂).toBlocks₁₂.map τ.1 =
        (τ.1 X.κ0 / 4) • (((aLin X x₁ x₂ τ)⁻¹ *
          Matrix.diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) * aLin X x₁ x₂ τ * M)ᵀ *
          X.Gm.map τ.1) := by
  have hG : X.Gm.map τ.1 * X.Gm⁻¹.map τ.1 = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv _ (Ne.isUnit X.Gm_det)]; simp
  have hG' := mul_eq_one_comm.1 hG
  have hu : ∀ γ : GL (Fin r) E, γ.1.map τ.1 * (γ⁻¹).1.map τ.1 = 1 := fun γ => by
    rw [← Matrix.map_mul, Units.mul_inv]; simp
  have hg : ∀ γ, IsUn X γ →
      (γ.1.map τ.1)ᵀ * X.Gm.map τ.1 * (γ.1.map τ.1).map conj = X.Gm.map τ.1 := fun γ h => by
    have := congrArg (fun m => m.map τ.1) (un_mat X h)
    simp only [Matrix.map_mul, HAct.map_ccT] at this
    exact this
  have hc : τ.1 X.κ0 / 4 ≠ 0 := by simp [kappa_ne X]
  have hc' : star (τ.1 X.κ0 / 4) = -(τ.1 X.κ0 / 4) := by
    rw [Complex.star_def, map_div₀, ← HAct.emb_cc, cc_kappa, map_neg, map_ofNat, neg_div]
  have hGh : (X.Gm.map τ.1)ᴴ = X.Gm.map τ.1 := by rw [← HAct.map_ccT, ccT_Gm]
  rw [aLin_eq] at hL
  rw [aAnti_eq] at hA
  obtain ⟨M, M', m1, m2, m3, m4, m5⟩ := cplx (prj_sq X) (diagonal_transpose _) hGh hG hc hc'
    (hx₁ τ).1 (hx₂ τ).1 (hu γ₁) (hu γ₂) (hg γ₁ h₁) (hg γ₂ h₂) hL hA rfl rfl
  have sm : ∀ (s : E) (m : Matrix (Fin r) (Fin r) E), (s • m).map τ.1 = τ.1 s • m.map τ.1 :=
    fun s m => by ext; simp
  have ad : ∀ (s m : Matrix (Fin r) (Fin r) E), (s + m).map τ.1 = s.map τ.1 + m.map τ.1 :=
    fun s m => by ext; simp
  have sb : ∀ (s m : Matrix (Fin r) (Fin r) E), (s - m).map τ.1 = s.map τ.1 - m.map τ.1 :=
    fun s m => by ext; simp
  simp only [hDen, hDen', dblZ, iota_eq, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, sm, ad, sb, Matrix.map_mul, transpose_map,
    map_inv₀, map_mul, map_div₀, map_ofNat, sgn_eq, aLin_eq, aAnti_eq]
  refine ⟨M, M', m1, m2, ?_, ?_, m5⟩
  · rw [m3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  · rw [m4, Matrix.mul_assoc, hG', Matrix.mul_one]
end GlobalTheory.SW.DblPair

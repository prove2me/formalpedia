-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.kZero_lmulC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:19.817665+00:00
-- url     : https://prove2.me/submissions/97a49d9c-7dff-4f35-a2ae-88d611c8a5b9

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_1b.hex_43.Thm_GlobalTheory_SW_KernSym_cj_mul
import Theorems.hex_2e.hex_9e.Thm_GlobalTheory_SW_KernSym_mix_mul
import Theorems.hex_d3.hex_68.Thm_GlobalTheory_SW_KernSym_det_mul_det_cj
import Theorems.hex_52.hex_4a.Thm_GlobalTheory_SW_KernSym_expM_unitary
import Theorems.hex_dc.hex_16.Thm_GlobalTheory_SW_KernSym_aLin_eq
import Theorems.hex_f3.hex_69.Thm_GlobalTheory_SW_KernSym_aAnti_eq
import Theorems.hex_bc.hex_8a.Thm_GlobalTheory_SW_KernSym_det_map_Gm
import Theorems.hex_2f.hex_cf.Thm_GlobalTheory_SW_KernSym_gram_eq_mul
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_SW_KernSym_kZero_eq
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
namespace GlobalTheory.SW.KernSym
theorem _root_.solution {u : X.Ψ → Matrix (Fin r) (Fin r) ℂ}
    (hu : ∀ (τ : X.Ψ) v w, hermC τ.1 X.Gm (u τ *ᵥ v) (u τ *ᵥ w) = hermC τ.1 X.Gm v w)
    (x₁ x₂ : Frame X.Ψ r) :
    kZero (n := n) X idx (X.lmulC u x₁) (X.lmulC u x₂) = kZero X idx x₁ x₂ := by
  funext z w
  rw [kZero_eq, kZero_eq]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hU : (u τ)ᵀ * X.Gm.map τ.1 * cj (u τ) = X.Gm.map τ.1 := by
    rw [← gram_eq_mul]
    ext a b
    have := hu τ (Pi.single a 1) (Pi.single b 1)
    simp only [mulVec_single_one] at this
    refine this.trans ?_
    simp [hermC, Pi.single_apply, apply_ite]
  have hd := det_mul_det_cj (det_map_Gm X τ) hU
  have h1 : IsUnit (u τ).det := IsUnit.of_mul_eq_one _ hd
  have h2 : IsUnit (cj (u τ)).det := IsUnit.of_mul_eq_one_right _ hd
  have hm (x : Frame X.Ψ r) : mat (X.lmulC u x) τ = u τ * mat x τ := rfl
  have h3 : (u τ)ᵀ * X.Gm.map τ.1 = X.Gm.map τ.1 * (cj (u τ))⁻¹ := by
    conv_rhs => rw [← hU, mul_nonsing_inv_cancel_right _ _ h2]
  have h4 : (cj (u τ))ᵀ * (X.Gm.map τ.1)ᵀ = (X.Gm.map τ.1)ᵀ * (u τ)⁻¹ := by
    conv_rhs => rw [← hU, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ h1]
  have hA : aLin X (X.lmulC u x₁) (X.lmulC u x₂) τ = aLin X x₁ x₂ τ * (u τ)⁻¹ := by
    simp only [aLin_eq, mix_mul, hm, cj_mul, transpose_mul, Matrix.mul_inv_rev, Matrix.mul_assoc, h4]
  have hB : aAnti X (X.lmulC u x₁) (X.lmulC u x₂) τ = aAnti X x₁ x₂ τ * (cj (u τ))⁻¹ := by
    simp only [aAnti_eq, mix_mul, hm, cj_mul, transpose_mul, Matrix.mul_inv_rev, Matrix.mul_assoc,
      h3]
  rw [kM, kM, hA, hB, expM_unitary _ _ _ _ (det_map_Gm X τ) hU, det_mul, det_mul, det_nonsing_inv,
    det_nonsing_inv, Ring.inverse_eq_inv', mul_mul_mul_comm, ← mul_inv, hd, inv_one, mul_one]
end GlobalTheory.SW.KernSym

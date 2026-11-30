-- Prove2me | solution 1 for GlobalTheory.ThFr.IsAdapted.hMat_mulVec_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:55.050258+00:00
-- url     : https://prove2.me/submissions/832c701a-e5c5-452c-8aa8-1b8a06d3a0d3

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_cc.hex_17.Thm_GlobalTheory_ThFr_eq_zero_of_sum_type
import Theorems.hex_b1.hex_86.Thm_GlobalTheory_ThFr_EF_smul_eq_sum
import Theorems.hex_81.hex_41.Thm_GlobalTheory_ThFr_mulVec_per_smul
import Theorems.hex_91.hex_88.Thm_GlobalTheory_ThFr_coe_int_smul
import Theorems.hex_37.hex_63.Thm_GlobalTheory_ThFr_hMat_mulVec_per
import Theorems.hex_ec.hex_fd.Thm_GlobalTheory_ThFr_isUnit_det_perMat
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (ξ : Fin r → E)
variable {X bas ξ}
variable (hs : IsSympl X bas)
include hs
variable {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
variable (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.ThFr
namespace IsAdapted
theorem _root_.solution (hξ : ξ ∈ X.Λ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ)
    (j : Fin g) :
    (hMat X bas idx x *ᵥ (perGe X x ξ τ ∘ idx)) j = -(I / 2 * X.c τ * conj (cuspLin X bas ξ τ j)) ∧
    (hMat X bas idx x *ᵥ (perLt X x ξ τ ∘ idx)) j = I / 2 * X.c τ * cuspLin X bas ξ τ j := by
  have h := eq_zero_of_sum_type X
    (A := fun τ => (hMat X bas idx x *ᵥ (perGe X x ξ τ ∘ idx)) j +
      I / 2 * X.c τ * conj (cuspLin X bas ξ τ j))
    (B := fun τ => (hMat X bas idx x *ᵥ (perLt X x ξ τ ∘ idx)) j +
      -(I / 2 * X.c τ * cuspLin X bas ξ τ j)) (fun α => by
      have h1 := mulVec_per_smul X idx (hMat X bas idx x) x 1 α ξ j
      have h2 := congrFun (hMat_mulVec_per X bas idx (isUnit_det_perMat idx hs hx)
        (bas.symm (α • ⟨ξ, hξ⟩))) j
      have h3 := EF_smul_eq_sum X α ξ (bas (Pi.single (Sum.inr j) 1))
      have h4 := EF_bas_inr hs (α • ⟨ξ, hξ⟩) j
      simp only [Pi.one_apply, one_mul] at h1
      simp only [hA.symm_smul_eq_zero hξ α (t := Sum.inr _) (by simp),
        LinearEquiv.apply_symm_apply, Pi.add_apply, mulVec, dotProduct, Int.cast_zero, mul_zero,
        Finset.sum_const_zero, add_zero] at h2
      rw [coe_int_smul] at h2 h4
      rw [h4] at h3
      push_cast at h3
      simp only [mul_add, add_add_add_comm (_ * _) (_ * (I / 2 * _ * _)), Finset.sum_add_distrib,
        cuspLin] at h1 h3 ⊢
      rw [← h1, ← h3, add_neg_eq_zero]
      exact h2) τ
  exact ⟨eq_neg_of_add_eq_zero_left h.1, add_neg_eq_zero.1 h.2⟩
end IsAdapted
end GlobalTheory.ThFr

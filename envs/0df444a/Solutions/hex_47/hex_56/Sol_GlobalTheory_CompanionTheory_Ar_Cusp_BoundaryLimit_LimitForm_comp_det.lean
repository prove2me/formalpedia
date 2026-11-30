-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.comp_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:45.432123+00:00
-- url     : https://prove2.me/submissions/901fd299-1767-47f6-acd7-3e1331720086

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_ca.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQHermitianAndRealPairing
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
theorem _root_.solution (Pr Y : Matrix (Fin g) (Fin g) ℝ) (hPP : Pr * Pr = Pr) (hPT : Prᵀ = Pr) (c : ℝ)
    (hc : 0 < c) (hlow : ∀ v : Fin g → ℝ, Pr *ᵥ v = v → c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Y *ᵥ v) :
    IsUnit (Pr * Y * Pr + (1 - Pr)).det := by
  refine Ne.isUnit fun h0 => ?_
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hx0
  set p : Fin g → ℝ := Pr *ᵥ x with hp
  set q : Fin g → ℝ := x - p with hq
  have hpp : Pr *ᵥ p = p := by rw [hp, Matrix.mulVec_mulVec, hPP]
  have hPq : Pr *ᵥ q = 0 := by rw [hq, Matrix.mulVec_sub, hpp, hp, sub_self]
  have hsymm : ∀ a b : Fin g → ℝ, a ⬝ᵥ Pr *ᵥ b = (Pr *ᵥ a) ⬝ᵥ b := by
    intro a b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT]
  have hexp : (Pr * Y * Pr + (1 - Pr)) *ᵥ x = Pr *ᵥ (Y *ᵥ p) + q := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  have h1 : x ⬝ᵥ (Pr *ᵥ (Y *ᵥ p) + q) = 0 := by rw [← hexp, hx, dotProduct_zero]
  have h2 : x ⬝ᵥ Pr *ᵥ (Y *ᵥ p) = p ⬝ᵥ Y *ᵥ p := by rw [hsymm]
  have h3 : x ⬝ᵥ q = q ⬝ᵥ q := by
    have : x = p + q := by rw [hq]; abel
    have h4 : p ⬝ᵥ q = 0 := by
      rw [hp, ← hsymm, hPq, dotProduct_zero]
    conv_lhs => rw [this]
    rw [add_dotProduct, h4, zero_add]
  rw [dotProduct_add, h2, h3] at h1
  have h5 := hlow p hpp
  have h6 : 0 ≤ p ⬝ᵥ p := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h7 : 0 ≤ q ⬝ᵥ q := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h8 : p ⬝ᵥ p = 0 := by
    have : c * (p ⬝ᵥ p) ≤ 0 := by linarith
    nlinarith
  have h9 : q ⬝ᵥ q = 0 := by
    have : 0 ≤ c * (p ⬝ᵥ p) := by positivity
    linarith
  have hp0 : p = 0 := dotProduct_self_eq_zero.1 h8
  have hq0 : q = 0 := dotProduct_self_eq_zero.1 h9
  have : x = p + q := by rw [hq]; abel
  rw [this, hp0, hq0, add_zero]
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm

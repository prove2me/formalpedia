-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.compInv_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:45.398209+00:00
-- url     : https://prove2.me/submissions/796a48b4-f40a-4794-91a7-003e16bc1f61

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
import Theorems.hex_47.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_comp_det
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (Pr Y : Matrix (Fin g) (Fin g) ℝ) (hPP : Pr * Pr = Pr) (hPT : Prᵀ = Pr)
    (hYT : Yᵀ = Y) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ v : Fin g → ℝ, Pr *ᵥ v = v → c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Y *ᵥ v) :
    (compInv Pr Y)ᵀ = compInv Pr Y ∧ compInv Pr Y * Y * Pr = Pr := by
  have hdet := comp_det Pr Y hPP hPT c hc hlow
  set M : Matrix (Fin g) (Fin g) ℝ := Pr * Y * Pr + (1 - Pr) with hM
  have hMT : Mᵀ = M := by
    simp only [hM, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, hPT, hYT, Matrix.mul_assoc]
  have hMP : M * Pr = Pr * Y * Pr := by
    rw [hM, add_mul, Matrix.mul_assoc (Pr * Y), hPP, sub_mul, one_mul, hPP, sub_self, add_zero]
  have hPM : Pr * M = Pr * Y * Pr := by
    rw [hM, mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, mul_sub, mul_one, hPP, sub_self,
      add_zero]
  have hcomm : M⁻¹ * Pr = Pr * M⁻¹ := by
    have h1 : M⁻¹ * (M * Pr) * M⁻¹ = M⁻¹ * (Pr * M) * M⁻¹ := by rw [hMP, hPM]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one] at h1
    exact h1.symm
  have hG : compInv Pr Y = M⁻¹ * Pr := by
    simp only [compInv]
    rw [← hM, ← hcomm, Matrix.mul_assoc, hPP]
  constructor
  · simp only [compInv]
    rw [← hM, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hMT, hPT,
      Matrix.mul_assoc]
  · rw [hG, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pr, ← hMP, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, one_mul]
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm

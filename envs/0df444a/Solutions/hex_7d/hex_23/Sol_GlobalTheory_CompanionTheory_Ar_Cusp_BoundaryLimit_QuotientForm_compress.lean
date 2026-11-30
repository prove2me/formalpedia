-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.compress
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:44:21.487424+00:00
-- url     : https://prove2.me/submissions/7e6ba7fd-8b73-4ab3-a61f-75314bd5b167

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
import Definitions.hex_f4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolution
import Theorems.hex_69.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_B_kill
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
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
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
local notation "κ[" R "]" => Matrix.map R (fun x : ℝ => (x : ℂ))
variable {g a : ℕ} {B : Fin a → Matrix (Fin g) (Fin g) ℤ} {Pr : Matrix (Fin g) (Fin g) ℝ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
theorem _root_.solution (hB : ∀ j, ((B j).map (fun x : ℤ => (x : ℝ))).PosSemidef)
    (hK : IsKerProj (∑ j, B j) Pr) (T : Matrix (Fin g) (Fin g) ℂ) (s : Fin a → ℂ) :
    Pr * (T + ∑ j, s j • (B j).map (fun x : ℤ => (x : ℂ))).map Complex.im * Pr =
      Pr * T.map Complex.im * Pr := by
  have h : (T + ∑ j, s j • (B j).map (fun x : ℤ => (x : ℂ))).map Complex.im
      = T.map Complex.im + ∑ j, (s j).im • (B j).map (fun x : ℤ => (x : ℝ)) := by
    ext p q
    simp [Matrix.sum_apply, Complex.im_sum]
  have h0 : (∑ j, (s j).im • (B j).map (fun x : ℤ => (x : ℝ))) * Pr = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ => by rw [Matrix.smul_mul, B_kill hB hK j, smul_zero]
  rw [h, mul_add, add_mul, mul_assoc Pr (∑ j, _), h0, mul_zero, add_zero]
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm

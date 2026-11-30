-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.rel_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:49.073324+00:00
-- url     : https://prove2.me/submissions/43af3c66-ad42-4188-baad-02a0d0fdfd3d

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
import Theorems.hex_a9.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_im_form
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τᵀ = τ) (G Pr : Matrix (Fin g) (Fin g) ℝ)
    (hGT : Gᵀ = G) (hGY : G * τ.map Complex.im * Pr = Pr) (u u' v v' : Fin g → ℤ)
    (hv : Pr *ᵥ (fun k => (v k : ℝ)) = fun k => (v k : ℝ))
    (hv' : Pr *ᵥ (fun k => (v' k : ℝ)) = fun k => (v' k : ℝ)) :
    (((fun k => (u k : ℂ)) + τ *ᵥ (fun k => (v k : ℂ))) ⬝ᵥ G.map (fun x : ℝ => (x : ℂ)) *ᵥ
      star ((fun k => (u' k : ℂ)) + τ *ᵥ (fun k => (v' k : ℂ)))).im =
      ((v ⬝ᵥ u' - u ⬝ᵥ v' : ℤ) : ℝ) := by
  have hsplit : ∀ u v : Fin g → ℤ, (fun k => (u k : ℂ)) + τ *ᵥ (fun k => (v k : ℂ)) =
      fun k => ((((fun k => (u k : ℝ)) + τ.map Complex.re *ᵥ (fun k => (v k : ℝ))) k : ℝ) : ℂ) +
        (((τ.map Complex.im *ᵥ (fun k => (v k : ℝ))) k : ℝ) : ℂ) * Complex.I := by
    intro u v
    funext k
    apply Complex.ext
    · simp [mulVec, dotProduct, Complex.re_sum]
    · simp [mulVec, dotProduct, Complex.im_sum]
  rw [hsplit u v, hsplit u' v', im_form]
  have hGb : ∀ w : Fin g → ℝ, Pr *ᵥ w = w → G *ᵥ (τ.map Complex.im *ᵥ w) = w := by
    intro w hw
    have h1 : (G * τ.map Complex.im * Pr) *ᵥ w = Pr *ᵥ w := by rw [hGY]
    rw [← Matrix.mulVec_mulVec, hw, ← Matrix.mulVec_mulVec] at h1
    exact h1
  have hXT : (τ.map Complex.re)ᵀ = τ.map Complex.re := by
    rw [← Matrix.transpose_map, hτ]
  have hGsym : ∀ p q : Fin g → ℝ, p ⬝ᵥ G *ᵥ q = (G *ᵥ p) ⬝ᵥ q := by
    intro p q
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGT]
  have hXsym : ∀ p q : Fin g → ℝ, p ⬝ᵥ τ.map Complex.re *ᵥ q = (τ.map Complex.re *ᵥ p) ⬝ᵥ q := by
    intro p q
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hXT]
  rw [hGsym, hGb _ hv, hGb _ hv', dotProduct_add, add_dotProduct, hXsym]
  have h4 : ∀ p q : Fin g → ℤ, ((p ⬝ᵥ q : ℤ) : ℝ) =
      (fun k => (p k : ℝ)) ⬝ᵥ (fun k => (q k : ℝ)) := by
    intro p q
    simp [dotProduct]
  push_cast
  rw [h4, h4]
  ring
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm

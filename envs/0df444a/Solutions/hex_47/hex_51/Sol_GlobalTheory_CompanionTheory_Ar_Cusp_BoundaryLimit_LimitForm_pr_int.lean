-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.pr_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:46.631956+00:00
-- url     : https://prove2.me/submissions/8ee777f7-73e4-474d-b31a-833cffa670c9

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
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6d.hex_31.Thm_GlobalTheory_T_exists_int_preimage_of_orthogonal_kernel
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
theorem _root_.solution (S : Matrix (Fin g) (Fin g) ℤ) (Pr : Matrix (Fin g) (Fin g) ℝ) (hP : IsKerProj S Pr)
    (hST : Sᵀ = S) (u : Fin g → ℤ) (hu : ∀ v : Fin g → ℤ, S *ᵥ v = 0 → u ⬝ᵥ v = 0) :
    Pr *ᵥ (fun k => (u k : ℝ)) = 0 := by
  obtain ⟨N, w, hN, hw⟩ := GlobalTheory.T.exists_int_preimage_of_orthogonal_kernel g S hST u hu
  obtain ⟨hPP, hPT, hker⟩ := hP
  set ur : Fin g → ℝ := fun k => (u k : ℝ) with hur
  set wr : Fin g → ℝ := fun k => (w k : ℝ) with hwr
  set p : Fin g → ℝ := Pr *ᵥ ur with hp
  have hSp : S.map (fun x : ℤ => (x : ℝ)) *ᵥ p = 0 :=
    (hker p).2 (by rw [hp, Matrix.mulVec_mulVec, hPP])
  have hSRT : (S.map (fun x : ℤ => (x : ℝ)))ᵀ = S.map (fun x : ℤ => (x : ℝ)) := by
    rw [← Matrix.transpose_map, hST]
  have h1 : (N : ℝ) • ur = S.map (fun x : ℤ => (x : ℝ)) *ᵥ wr := by
    funext k
    have := congrFun hw k
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at this
    simp only [hur, hwr, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply]
    exact_mod_cast this
  have h2 : p ⬝ᵥ p = p ⬝ᵥ ur := by
    have hPp : Pr *ᵥ p = p := by rw [hp, Matrix.mulVec_mulVec, hPP]
    calc p ⬝ᵥ p = p ⬝ᵥ (Pr *ᵥ ur) := rfl
      _ = (Pr *ᵥ p) ⬝ᵥ ur := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT]
      _ = p ⬝ᵥ ur := by rw [hPp]
  have h3 : (N : ℝ) * (p ⬝ᵥ ur) = 0 := by
    rw [← smul_eq_mul, ← dotProduct_smul, h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hSRT, hSp, zero_dotProduct]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h4 : p ⬝ᵥ p = 0 := by
    rw [h2]
    exact (mul_eq_zero.1 h3).resolve_left hN'
  exact dotProduct_self_eq_zero.1 h4
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm

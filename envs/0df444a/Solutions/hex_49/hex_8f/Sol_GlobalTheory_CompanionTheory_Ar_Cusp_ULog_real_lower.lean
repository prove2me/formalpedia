-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ULog.real_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:23.353944+00:00
-- url     : https://prove2.me/submissions/d4dba612-c6d3-478e-b406-9d1f5252496f

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
import Theorems.hex_33.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_inv_quad_lower
import Theorems.hex_eb.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_int_sq_ge
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ULog
theorem _root_.solution {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (ht : 0 < t)
    (hc : (Y - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef) (hc0 : 0 < c)
    (hle : (t • (1 : Matrix (Fin g) (Fin g) ℝ) - Y).PosSemidef)
    (X : Matrix (Fin g) (Fin g) ℝ) (a n : Fin g → ℤ) (hne : a ≠ 0 ∨ n ≠ 0) :
    min c t⁻¹ ≤
      (((fun k => (a k : ℝ)) + (fun k => (n k : ℝ)) ᵥ* X) ⬝ᵥ Y⁻¹ *ᵥ
        ((fun k => (a k : ℝ)) + (fun k => (n k : ℝ)) ᵥ* X)) +
      ((fun k => (n k : ℝ)) ᵥ* Y) ⬝ᵥ Y⁻¹ *ᵥ ((fun k => (n k : ℝ)) ᵥ* Y) := by
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).1 hY.isUnit
  have hYs : Yᵀ = Y := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY.isHermitian
  have hinv : (Y⁻¹).PosSemidef := hY.inv.posSemidef
  have hq : ∀ p : Fin g → ℝ, 0 ≤ p ⬝ᵥ Y⁻¹ *ᵥ p := by
    intro p
    have := hinv.dotProduct_mulVec_nonneg p
    simpa using this
  by_cases hn : n = 0
  · have ha : a ≠ 0 := by
      rcases hne with h | h
      · exact h
      · exact absurd hn h
    subst hn
    have h0 : (fun k => (((0 : Fin g → ℤ) k : ℤ) : ℝ)) = 0 := by
      funext k
      simp
    rw [h0, zero_vecMul, zero_vecMul, add_zero]
    have h1 := inv_quad_lower hY ht hle (fun k => (a k : ℝ))
    have h2 := int_sq_ge ha
    have ht' : 0 < t⁻¹ := inv_pos.2 ht
    have h3 : t⁻¹ ≤ t⁻¹ * ((fun k => (a k : ℝ)) ⬝ᵥ (fun k => (a k : ℝ))) :=
      le_mul_of_one_le_right ht'.le h2
    simp only [dotProduct_zero, mulVec_zero, add_zero]
    exact (min_le_right _ _).trans (h3.trans h1)
  · obtain ⟨N, hN⟩ : ∃ N : Fin g → ℝ, N = fun k => (n k : ℝ) := ⟨_, rfl⟩
    have e1 : N ᵥ* Y = Y *ᵥ N := by
      rw [← mulVec_transpose, hYs]
    have e2 : Y⁻¹ *ᵥ (Y *ᵥ N) = N := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
    have h1 : 0 ≤ N ⬝ᵥ (Y - c • (1 : Matrix (Fin g) (Fin g) ℝ)) *ᵥ N := by
      have := hc.dotProduct_mulVec_nonneg N
      simpa using this
    have e3 : N ⬝ᵥ (Y - c • (1 : Matrix (Fin g) (Fin g) ℝ)) *ᵥ N = N ⬝ᵥ Y *ᵥ N - c * (N ⬝ᵥ N) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h2 : 1 ≤ N ⬝ᵥ N := by
      rw [hN]
      exact int_sq_ge hn
    rw [← hN, e1, e2, dotProduct_comm (Y *ᵥ N) N]
    rw [e3] at h1
    have h3 := hq ((fun k => (a k : ℝ)) + N ᵥ* X)
    have h4 : c ≤ c * (N ⬝ᵥ N) := le_mul_of_one_le_right hc0.le h2
    have h5 := min_le_left c t⁻¹
    rw [← hN] at *
    linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog

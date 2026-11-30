-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.logBound_inv_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:44.589196+00:00
-- url     : https://prove2.me/submissions/8c06554a-1c49-417e-866b-e3a3d8d5be6a

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_fa.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivialization
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PAnalyticDerivBound
import Definitions.hex_00.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramEntryDeriv
import Definitions.hex_f5.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryBound
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
import Theorems.hex_4f.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_subframe_inv_bounds
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_conjTranspose_mul_mul_le_of_le
import Theorems.hex_30.hex_59.Thm_GlobalTheory_inv_le_inv_of_posDef_of_le
import Theorems.hex_f2.hex_7b.Thm_GlobalTheory_inv_real_smul_of_posDef
import Theorems.hex_0a.hex_32.Thm_GlobalTheory_inv_smul_one_le_inv_of_le_smul_one
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_1c.hex_fd.Thm_GlobalTheory_posDef_of_le
import Theorems.hex_8d.hex_bf.Thm_GlobalTheory_real_smul_le_real_smul_of_le
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_03.hex_87.Thm_GlobalTheory_transpose_le_transpose_of_le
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
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {g m : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) (F : Matrix (Fin g) (Fin m) ℂ)
    {c D δ K : ℝ} (hc : 0 < c) (hD : 0 < D) (hδ : 0 < δ) (hK : 0 < K)
    (h1 : (Y - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef)
    (h2 : (D • (1 : Matrix (Fin g) (Fin g) ℝ) - Y).PosSemidef)
    (h3 : δ • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ Fᴴ * F)
    (h4 : Fᴴ * F ≤ K • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    (Real.pi * (c⁻¹ * K))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
        (Real.pi • (Fᴴ * ((Y⁻¹).map Complex.ofReal)ᵀ * F))⁻¹ ∧
      (Real.pi • (Fᴴ * ((Y⁻¹).map Complex.ofReal)ᵀ * F))⁻¹ ≤
        (Real.pi * (D⁻¹ * δ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  obtain ⟨b1, b2⟩ := GlobalTheory.CompanionTheory.Ar.Flat.subframe_inv_bounds Y hc hD h1 h2
  have t1 := GlobalTheory.transpose_le_transpose_of_le b1
  have t2 := GlobalTheory.transpose_le_transpose_of_le b2
  have e : ∀ t : ℝ, (t • (1 : Matrix (Fin g) (Fin g) ℂ))ᵀ = t • (1 : Matrix (Fin g) (Fin g) ℂ) := by
    intro t
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  rw [e] at t1 t2
  have l1 := GlobalTheory.conjTranspose_mul_mul_le_of_le t1 F
  have l2 := GlobalTheory.conjTranspose_mul_mul_le_of_le t2 F
  have e2 : ∀ t : ℝ, Fᴴ * (t • (1 : Matrix (Fin g) (Fin g) ℂ)) * F = t • (Fᴴ * F) := by
    intro t
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [e2] at l1 l2
  obtain ⟨S, hS⟩ : ∃ S, S = Fᴴ * ((Y⁻¹).map Complex.ofReal)ᵀ * F := ⟨_, rfl⟩
  rw [← hS] at l1 l2 ⊢
  have hpi := Real.pi_pos
  have p1 : (Real.pi * (D⁻¹ * δ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ Real.pi • S := by
    have q1 := GlobalTheory.real_smul_le_real_smul_of_le h3 (inv_pos.2 hD).le
    rw [smul_smul] at q1
    have q2 := GlobalTheory.real_smul_le_real_smul_of_le (q1.trans l1) hpi.le
    rwa [smul_smul] at q2
  have p2 : Real.pi • S ≤ (Real.pi * (c⁻¹ * K)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    have q1 := GlobalTheory.real_smul_le_real_smul_of_le h4 (inv_pos.2 hc).le
    rw [smul_smul] at q1
    have q2 := GlobalTheory.real_smul_le_real_smul_of_le (l2.trans q1) hpi.le
    rwa [smul_smul] at q2
  have ha : 0 < Real.pi * (D⁻¹ * δ) := by positivity
  have hb : 0 < Real.pi * (c⁻¹ * K) := by positivity
  have pa : ((Real.pi * (D⁻¹ * δ)) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef :=
    Matrix.PosDef.one.smul ha
  have hΓ : (Real.pi • S).PosDef := GlobalTheory.posDef_of_le pa p1
  refine ⟨GlobalTheory.inv_smul_one_le_inv_of_le_smul_one hΓ hb p2, ?_⟩
  have i1 := GlobalTheory.inv_le_inv_of_posDef_of_le pa p1
  rwa [GlobalTheory.inv_real_smul_of_posDef Matrix.PosDef.one ha.ne', inv_one] at i1
end GlobalTheory.CompanionTheory.Ar.Cusp

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.dense_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:13:13.894138+00:00
-- url     : https://prove2.me/submissions/dafe2c2a-b14d-4de0-b283-7ba6d6e20f47

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ}
variable {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) :
    Dense {w : Fin g → ℂ | ∃ N : ℕ, 1 ≤ N ∧ (N : ℂ) • w ∈ Λ} := by
  haveI : IsZLattice ℝ Λ := ⟨hs⟩
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  intro w
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ i, ‖b i‖) / ε)
  have hC : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (div_nonneg hC hε.le) hN
  have hN1 : 1 ≤ N := by exact_mod_cast hN0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set y : Fin g → ℂ := (ZSpan.floor b ((N : ℝ) • w) : Fin g → ℂ) with hy
  have hyΛ : y ∈ Λ := by
    have h : y ∈ Submodule.span ℤ (Set.range b) := (ZSpan.floor b ((N : ℝ) • w)).2
    rwa [show Submodule.span ℤ (Set.range b) = Λ from
      Module.Basis.ofZLatticeBasis_span ℝ Λ _] at h
  refine ⟨(N : ℂ)⁻¹ • y, ⟨N, hN1, ?_⟩, ?_⟩
  · rwa [smul_smul, mul_inv_cancel₀ hNc, one_smul]
  · have e1 : ZSpan.fract b ((N : ℝ) • w) = (N : ℝ) • w - y := rfl
    have e2 : w - (N : ℂ)⁻¹ • y = ((N : ℝ)⁻¹) • ZSpan.fract b ((N : ℝ) • w) := by
      rw [e1, smul_sub, smul_smul, inv_mul_cancel₀ hN0.ne', one_smul]
      congr 1
      ext i
      simp
    rw [dist_eq_norm, e2, norm_smul, norm_inv, Real.norm_of_nonneg hN0.le, inv_mul_lt_iff₀ hN0]
    refine lt_of_le_of_lt (ZSpan.norm_fract_le b _) ?_
    rwa [div_lt_iff₀ hε, ] at hN
end GlobalTheory.CompanionTheory.ThetaSpan

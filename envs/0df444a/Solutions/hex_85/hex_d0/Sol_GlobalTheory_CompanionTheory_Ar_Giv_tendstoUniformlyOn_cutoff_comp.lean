-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.tendstoUniformlyOn_cutoff_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:57:26.927654+00:00
-- url     : https://prove2.me/submissions/271214a9-a4b7-42a5-bbc1-e0f179a49361

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_2d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DominatedConvergenceExhaustionStatement
import Definitions.hex_4f.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailLogBoundLocalIntegrableStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_c7.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvDensOfOpen
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_14.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralRegularizedConvergence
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
open MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {β X : Type*} (σ : β → X) (c : X → ℝ)
    (hc : ∀ x, 0 ≤ c x ∧ c x ≤ 1) (F : ℝ → X → ℝ) (f : X → ℝ) (l : Filter ℝ) (K : Set X)
    (E : Set β) (hE : ∀ y ∈ E, σ y ∈ K) (h : TendstoUniformlyOn F f l K) :
    TendstoUniformlyOn (fun t y => c (σ y) * F t (σ y)) (fun y => c (σ y) * f (σ y)) l E := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with t ht y hy
  have h1 := ht (σ y) (hE y hy)
  rw [Real.dist_eq] at h1 ⊢
  calc |c (σ y) * f (σ y) - c (σ y) * F t (σ y)|
      = c (σ y) * |f (σ y) - F t (σ y)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hc _).1]
    _ ≤ 1 * |f (σ y) - F t (σ y)| := mul_le_mul_of_nonneg_right (hc _).2 (abs_nonneg _)
    _ < ε := by simpa using h1
end GlobalTheory.CompanionTheory.Ar.Giv

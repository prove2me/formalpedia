-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_regularised_bd2e1f68334c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:05:02.555906+00:00
-- url     : https://prove2.me/submissions/8434adb8-5640-429f-b1d4-281f4cba4534

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_63.hex_03.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_phReg_e11cf95621ae
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {X : Type} [TopologicalSpace X] {D : ℕ} {A : FinHolAtlas D X} (B : BoundedPshData A)
  (ρ : Mollifier D)
variable {η : Fin B.N → X → ℝ} {Cη : ℝ} (hη : B.IsCutoffFamily η Cη)
include hη
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {δ t ε : ℝ}
    (hδ : ∀ j, cthickening δ ((B.chart j) '' closure (B.mid j)) ⊆ (B.chart j).target)
    (ht : 0 < t) (htδ : t ≤ δ) (hε : 0 < ε) (x : X) :
    B.ph x ≤ B.regularised ρ t ε η x := by
  classical
  obtain ⟨j₀, hj₀⟩ := B.cover x
  have hx₀ : x ∈ B.mid j₀ := B.inner_subset_mid j₀ hj₀
  have hb := regMax_bounds (ι := {j // x ∈ B.mid j}) hε (fun j => B.phReg ρ t j x + 4 * ε * η j x)
  have hle : B.phReg ρ t j₀ x + 4 * ε * η j₀ x ≤
      tmax (fun j : {j // x ∈ B.mid j} => B.phReg ρ t j x + 4 * ε * η j x) :=
    Finset.le_sup' (fun j : {j // x ∈ B.mid j} => B.phReg ρ t j x + 4 * ε * η j x)
      (Finset.mem_univ ⟨j₀, hx₀⟩)
  rw [hη.eq_zero j₀ x hj₀] at hle
  have e1 := boundedPsh_le_phReg B ρ hδ ht htδ j₀ hx₀
  simp only [BoundedPshData.regularised, PotentialCharts.glue]
  linarith [hb.1]
end GroundTheory.Heights₂.Heights.LowerBoundFree

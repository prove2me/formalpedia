-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.glue_local_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:45:56.935539+00:00
-- url     : https://prove2.me/submissions/58c1f5b4-0572-4a75-9e97-9dfd93f22453

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_63.hex_a7.Thm_ReciprocityTheory_AnForm_P_chartBall_isOpen
import Theorems.hex_0c.hex_36.Thm_ReciprocityTheory_AnForm_P_chartBall_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
theorem _root_.solution [T2Space X] (B : FinHolAtlas e X)
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target)
    (y₀ : X) (k₀ : Fin B.n) (hk₀ : y₀ ∈ chartBall B k₀ 1) :
    ∃ W : Set X, IsOpen W ∧ y₀ ∈ W ∧ W ⊆ chartBall B k₀ 1 ∧
      (∀ j, y₀ ∈ chartBall B j (5 / 4) → W ⊆ chartBall B j (5 / 4)) ∧
      ∀ (f η : Fin B.n → X → ℝ) (δ Mb : ℝ), 0 ≤ δ → δ ≤ 1 →
        (∀ j, ∀ y ∈ chartBall B j 1, η j y = 0) → (∀ j, ∀ y ∉ chartBall B j (9 / 8), η j y = -1) →
        (∀ j, ∀ y ∈ chartBall B j (5 / 4), |f j y| ≤ Mb) →
        (∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f j y - f k y| ≤ δ) →
        ∀ j, y₀ ∉ chartBall B j (5 / 4) → ∀ y ∈ W,
          glueArg B f η δ Mb j y + δ ≤ glueArg B f η δ Mb k₀ y := by
  classical
  set Kc : Fin B.n → Set X := fun j => (B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8)
  have hKsub : ∀ j, closedBall (0 : Fin e → ℂ) (9 / 8) ⊆ (B.chart j).target :=
    fun j => (closedBall_subset_closedBall (by norm_num)).trans (h2 j)
  have hKcl : ∀ j, IsClosed (Kc j) := fun j =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((B.chart j).continuousOn_symm.mono (hKsub j))).isClosed
  have hKin : ∀ j, Kc j ⊆ chartBall B j (5 / 4) := by
    rintro j _ ⟨z, hz, rfl⟩
    refine ⟨(B.chart j).map_target (hKsub j hz), ?_⟩
    rw [Set.mem_preimage, (B.chart j).right_inv (hKsub j hz)]
    exact closedBall_subset_ball (by norm_num) hz
  have hnotK : ∀ j, ∀ y, y ∉ Kc j → y ∉ chartBall B j (9 / 8) := by
    intro j y hy hb
    exact hy ⟨B.chart j y, ball_subset_closedBall hb.2, (B.chart j).left_inv hb.1⟩
  let I : Finset (Fin B.n) := Finset.univ.filter fun j => y₀ ∈ chartBall B j (5 / 4)
  refine ⟨chartBall B k₀ 1 ∩ (⋂ j ∈ I, chartBall B j (5 / 4)) ∩ ⋂ j ∈ Iᶜ, (Kc j)ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((chartBall_isOpen B k₀ 1).inter ?_).inter ?_
    · exact isOpen_biInter_finset fun j _ => chartBall_isOpen B j _
    · exact isOpen_biInter_finset fun j _ => (hKcl j).isOpen_compl
  · refine ⟨⟨hk₀, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter]; intro j hj; simpa [I] using hj
    · simp only [Set.mem_iInter]
      intro j hj hK
      have : y₀ ∈ chartBall B j (5 / 4) := hKin j hK
      simp [I, this] at hj
  · exact fun y hy => hy.1.1
  · intro j hj y hy
    have := hy.1.2
    simp only [Set.mem_iInter] at this
    exact this j (by simpa [I] using hj)
  · intro f η δ Mb hδ0 hδ1 hη0 hη1 hMb hov j hj y hy
    have hyK : y ∉ Kc j := by
      have := hy.2
      simp only [Set.mem_iInter] at this
      exact this j (by simpa [I] using hj)
    have hy0 : y ∈ chartBall B k₀ 1 := hy.1.1
    have hy5 : y ∈ chartBall B k₀ (5 / 4) := chartBall_mono B k₀ (by norm_num) hy0
    have hk : glueArg B f η δ Mb k₀ y = f k₀ y := by
      simp [glueArg, hy5, hη0 k₀ y hy0]
    rw [hk]
    unfold glueArg
    split_ifs with hj5
    · rw [hη1 j y (hnotK j y hyK)]
      have := hov j k₀ y ⟨hj5, hy5⟩
      have := (abs_le.1 this).2
      linarith [hδ0]
    · have := (abs_le.1 (hMb k₀ y hy5)).1
      linarith
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2

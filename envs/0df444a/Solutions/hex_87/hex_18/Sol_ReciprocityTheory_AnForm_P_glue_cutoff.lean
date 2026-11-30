-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.glue_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:03.007101+00:00
-- url     : https://prove2.me/submissions/c71a5784-a706-47cc-a503-dbe08fadb7bd

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Theorems.hex_9e.hex_c6.Thm_ReciprocityTheory_AnForm_P_polydiscCutoff_nonneg
import Theorems.hex_82.hex_91.Thm_ReciprocityTheory_AnForm_P_cutP_le_one
import Theorems.hex_a4.hex_ae.Thm_ReciprocityTheory_AnForm_P_polydiscCutoff_eq_one_of_mem_ball
import Theorems.hex_74.hex_31.Thm_ReciprocityTheory_AnForm_P_polydiscCutoff_eq_zero_of_not_mem_ball
import Theorems.hex_8b.hex_c9.Thm_ReciprocityTheory_AnForm_P_cutP_contDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
private theorem smooth_glueCut_of_compatible {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (A B : FinHolAtlas e X) (hAB : A.Compatible B)
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) (j : Fin B.n) :
    A.Smooth (glueCut B j) := by
  have hCt : closedBall (0 : Fin e → ℂ) (9 / 8) ⊆ (B.chart j).target :=
    (closedBall_subset_closedBall (by norm_num)).trans (h2 j)
  have hCc : IsClosed ((B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((B.chart j).continuousOn_symm.mono hCt)).isClosed
  have hCsrc : (B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8) ⊆ (B.chart j).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (B.chart j).map_target (hCt hz)
  have hout : ∀ y, y ∉ (B.chart j).symm '' closedBall (0 : Fin e → ℂ) (9 / 8) →
      glueCut B j y = -1 := by
    intro y hy
    unfold glueCut
    split_ifs with hys
    · have hn : B.chart j y ∉ ball (0 : Fin e → ℂ) (9 / 8) := fun hb =>
        hy ⟨B.chart j y, ball_subset_closedBall hb, (B.chart j).left_inv hys⟩
      rw [polydiscCutoff_eq_zero_of_not_mem_ball hn]
      ring
    · rfl
  intro k
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  by_cases hxs : (A.chart k).symm x ∈ (B.chart j).source
  · refine ⟨(A.chart k).target ∩ (A.chart k).symm ⁻¹' (B.chart j).source,
      (A.chart k).isOpen_inter_preimage_symm (B.chart j).open_source, ⟨hx.1, hxs⟩, ?_⟩
    have hR : ContDiffOn ℝ ∞ (B.chart j ∘ (A.chart k).symm)
        ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (B.chart j).source) :=
      ((hAB.1 k j).contDiffOn (n := ∞) ((A.chart k).isOpen_inter_preimage_symm
        (B.chart j).open_source).uniqueDiffOn).restrict_scalars ℝ
    have hc := (cutP_contDiff.comp_contDiffOn hR).sub (contDiffOn_const (c := (1 : ℝ)))
    refine (hc.mono Set.inter_subset_right).congr ?_
    intro z hz
    show glueCut B j ((A.chart k).symm z) = cutP (B.chart j ((A.chart k).symm z)) - 1
    unfold glueCut
    exact if_pos hz.2.2
  · refine ⟨(A.chart k).target ∩ (A.chart k).symm ⁻¹' ((B.chart j).symm '' closedBall 0 (9 / 8))ᶜ,
      (A.chart k).isOpen_inter_preimage_symm hCc.isOpen_compl, ⟨hx.1, fun hc => hxs (hCsrc hc)⟩, ?_⟩
    refine (contDiffOn_const (c := (-1 : ℝ))).congr ?_
    intro z hz
    exact hout _ hz.2.2
section Glue
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end Glue
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : GlueCutoffStatement := by
  intro e X _ _ A B hAB h2
  refine ⟨glueCut B, fun j => ⟨smooth_glueCut_of_compatible A B hAB h2 j, fun y => ?_, fun y hy => ?_,
    fun y hy => ?_⟩⟩
  · unfold glueCut
    split_ifs
    · constructor <;> linarith [polydiscCutoff_nonneg (B.chart j y), cutP_le_one (B.chart j y)]
    · norm_num
  · unfold glueCut
    rw [if_pos hy.1, polydiscCutoff_eq_one_of_mem_ball hy.2, sub_self]
  · unfold glueCut
    split_ifs with hys
    · have hn : B.chart j y ∉ ball (0 : Fin e → ℂ) (9 / 8) := fun hb =>
        hy (show y ∈ (B.chart j).source ∩ B.chart j ⁻¹' ball 0 (9 / 8) from ⟨hys, hb⟩)
      rw [polydiscCutoff_eq_zero_of_not_mem_ball hn]
      norm_num
    · rfl
end ReciprocityTheory.AnForm.P

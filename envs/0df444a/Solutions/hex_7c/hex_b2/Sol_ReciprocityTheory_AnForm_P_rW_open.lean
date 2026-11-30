-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.rW_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:54.033058+00:00
-- url     : https://prove2.me/submissions/cd797b59-d709-4652-af0a-9e65f7649ef6

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open Filter Topology LeviFormBoundaryTopology
open scoped ContDiff
private lemma continuousAt_of_continuousOn_chart_comp {e : ℕ} {X β : Type} [TopologicalSpace X] [TopologicalSpace β]
    (A : FinHolAtlas e X) {U : Set X} (hU : IsOpen U) {f : X → β}
    (hf : ∀ j, ContinuousOn (f ∘ (A.chart j).symm) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {y : X} (hy : y ∈ U) : ContinuousAt f y := by
  obtain ⟨j, hj⟩ := A.cover y
  have hmem : (A.chart j) y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U := by
    refine ⟨(A.chart j).map_source hj, ?_⟩
    show (A.chart j).symm ((A.chart j) y) ∈ U
    rw [(A.chart j).left_inv hj]
    exact hy
  have h1 : ContinuousAt (f ∘ (A.chart j).symm) ((A.chart j) y) :=
    (hf j).continuousAt (((A.chart j).isOpen_inter_preimage_symm hU).mem_nhds hmem)
  have h2 : ContinuousAt ((f ∘ (A.chart j).symm) ∘ (A.chart j)) y :=
    ContinuousAt.comp h1 ((A.chart j).continuousAt hj)
  refine h2.congr ?_
  filter_upwards [(A.chart j).open_source.mem_nhds hj] with z hz
  simp only [Function.comp_apply, (A.chart j).left_inv hz]
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open Filter Topology LeviFormBoundaryTopology
open scoped ContDiff
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : RWOpenStatement := by
  intro e X _ A L s hL hs
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨hL1, _⟩ := hL
  have hN : Continuous (fun y => ‖s y y‖ * Real.exp (-L.φ y y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have h1 : ContinuousAt (s y) y :=
      continuousAt_of_continuousOn_chart_comp A (L.isOpen_U y) (fun j => (hs1 y j).continuousOn) (L.mem_U y)
    have h2 : ContinuousAt (L.φ y) y :=
      continuousAt_of_continuousOn_chart_comp A (L.isOpen_U y) (fun j => (hL1 y j).continuousOn) (L.mem_U y)
    refine (h1.norm.mul h2.neg.rexp).congr ?_
    filter_upwards [(L.isOpen_U y).mem_nhds (L.mem_U y)] with z hz
    exact (hs2 z y z ⟨L.mem_U z, hz⟩).symm
  have hB : (bdry s)ᶜ = (fun y => ‖s y y‖ * Real.exp (-L.φ y y)) ⁻¹' {0}ᶜ := by
    ext y
    simp [bdry, Real.exp_ne_zero]
  have hopen : IsOpen (bdry s)ᶜ := by
    rw [hB]
    exact isOpen_compl_singleton.preimage hN
  have hcont : ContinuousOn (rW L s) (bdry s)ᶜ := by
    have hne : ∀ y ∈ (bdry s)ᶜ, ‖s y y‖ * Real.exp (-L.φ y y) ≠ 0 := by
      intro y hy
      rw [hB] at hy
      exact hy
    show ContinuousOn (fun y => Real.exp 1 - 2 * Real.log (‖s y y‖ * Real.exp (-L.φ y y))) _
    exact continuousOn_const.sub (continuousOn_const.mul (hN.continuousOn.log hne))
  exact ⟨hcont, fun R => hcont.isOpen_inter_preimage hopen isOpen_Iio⟩
end ReciprocityTheory.AnForm.P

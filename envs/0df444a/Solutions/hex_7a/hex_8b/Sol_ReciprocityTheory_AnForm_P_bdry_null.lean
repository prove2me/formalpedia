-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.bdry_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:47.822312+00:00
-- url     : https://prove2.me/submissions/29224662-4a2f-490e-a694-0597d7415893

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
private lemma isClosed_bdry_of_isSection' {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (L : LocPot X) (s : X → X → ℂ) (hL : IsPotential A L) (hs : IsSection A L s) :
    IsClosed (bdry s) := by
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
  have hB : bdry s = (fun y => ‖s y y‖ * Real.exp (-L.φ y y)) ⁻¹' {0} := by
    ext y
    simp [bdry, Real.exp_ne_zero]
  rw [hB]
  exact isClosed_singleton.preimage hN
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
theorem _root_.solution : BdryNullStatement := by
  intro e X _ _ _ _ _ A L s n m W hL hs hsnc Φ hΦ
  have hB : IsClosed (bdry s) := isClosed_bdry_of_isSection' A L s hL hs
  unfold maMeasure
  split_ifs with h
  swap
  · simp
  simp only [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hT : MeasurableSet (A.chart j).target := (A.chart j).open_target.measurableSet
  rw [Measure.map_apply_of_aemeasurable (((A.chart j).continuousOn_symm.aemeasurable hT).mono_ac
    (withDensity_absolutelyContinuous _ _)) hB.measurableSet]
  have hnull : (volume.restrict (A.chart j).target) ((A.chart j).symm ⁻¹' bdry s) = 0 := by
    rw [Measure.restrict_apply' hT]
    apply measure_null_of_locally_null
    intro z hz
    obtain ⟨hzB, hzT⟩ := hz
    obtain ⟨ψ, hψc, hyψ, hψU, σ, -, -, uh, -, huh0, hfac⟩ := hsnc ((A.chart j).symm z)
    have hN : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' ψ.source) :=
      (A.chart j).isOpen_inter_preimage_symm ψ.open_source
    refine ⟨((A.chart j).symm ⁻¹' bdry s ∩ (A.chart j).target) ∩
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' ψ.source),
      inter_mem_nhdsWithin _ (hN.mem_nhds ⟨hzT, hyψ⟩), ?_⟩
    have hzero : ∀ y' ∈ ψ.source, y' ∈ bdry s → ∃ i, ψ y' i = 0 := by
      intro y' hy' hy'B
      have h1 := hs.2 y' ((A.chart j).symm z) y' ⟨L.mem_U y', hψU hy'⟩
      have h2 : s y' y' = 0 := hy'B
      rw [h2, norm_zero, zero_mul] at h1
      have h3 : s ((A.chart j).symm z) y' = 0 := by
        rcases mul_eq_zero.mp h1.symm with h | h
        · exact norm_eq_zero.mp h
        · exact absurd h (Real.exp_ne_zero _)
      rw [hfac y' hy'] at h3
      have hprod := (mul_eq_zero.mp h3).resolve_left (huh0 y' hy')
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
      rcases hσk : σ k with _ | i
      · simp [hσk] at hk
      · simp only [hσk] at hk
        refine ⟨i, ?_⟩
        by_contra hne
        exact pow_ne_zero _ hne hk
    have hsub : ((A.chart j).symm ⁻¹' bdry s ∩ (A.chart j).target) ∩
        ((A.chart j).target ∩ (A.chart j).symm ⁻¹' ψ.source) ⊆
        ⋃ i, ((A.chart j) ∘ ψ.symm) '' ((ψ.target ∩ ψ.symm ⁻¹' (A.chart j).source) ∩ {p | p i = 0}) := by
      rintro z' ⟨⟨hz'B, hz'T⟩, -, hz'ψ⟩
      obtain ⟨i, hi⟩ := hzero _ hz'ψ hz'B
      refine Set.mem_iUnion.mpr ⟨i, ψ ((A.chart j).symm z'), ⟨⟨ψ.map_source hz'ψ, ?_⟩, hi⟩, ?_⟩
      · show ψ.symm (ψ ((A.chart j).symm z')) ∈ (A.chart j).source
        rw [ψ.left_inv hz'ψ]
        exact (A.chart j).map_target hz'T
      · show (A.chart j) (ψ.symm (ψ ((A.chart j).symm z'))) = z'
        rw [ψ.left_inv hz'ψ, (A.chart j).right_inv hz'T]
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hdiff : DifferentiableOn ℝ ((A.chart j) ∘ ψ.symm)
        ((ψ.target ∩ ψ.symm ⁻¹' (A.chart j).source) ∩ {p | p i = 0}) :=
      ((hψc j).2.differentiableOn.restrictScalars ℝ).mono Set.inter_subset_left
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff ?_
    refine measure_mono_null Set.inter_subset_right ?_
    exact Measure.pi_hyperplane _ i 0
  exact withDensity_absolutelyContinuous _ _ hnull
end ReciprocityTheory.AnForm.P

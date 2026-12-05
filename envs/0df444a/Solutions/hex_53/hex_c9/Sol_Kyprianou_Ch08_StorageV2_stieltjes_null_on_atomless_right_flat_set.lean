-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.stieltjes_null_on_atomless_right_flat_set
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:31:05.999741+00:00
-- url     : https://prove2.me/submissions/4a153708-6676-4aad-af1a-48868bd62be9

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal

/-! Adapted from the accepted Avram positive-barrier proof, Prove2Me
submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d. -/

theorem solution (g : StieltjesFunction ℝ) (U : Set ℝ)
    (hU : ∀ t ∈ U, leftLim g t = g t ∧ ∃ δ > 0, ∀ s ∈ Ico t (t + δ), g s = g t) :
    g.measure U = 0 := by
  choose! δ hδ hconst using fun t ht => (hU t ht).2
  set O := ⋃ t ∈ U, Ioo t (t + δ t) with hO
  have hIoo : ∀ t ∈ U, g.measure (Ioo t (t + δ t)) = 0 := by
    intro t ht
    rw [StieltjesFunction.measure_Ioo]
    have hl : leftLim g (t + δ t) = g t := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show t < t + δ t by linarith [hδ t ht])] with s hs
      exact (hconst t ht s ⟨hs.1.le, hs.2⟩).symm
    rw [hl, sub_self, ENNReal.ofReal_zero]
  have hOnull : g.measure O = 0 := by
    apply measure_null_of_locally_null
    intro x hx
    rw [hO, mem_iUnion₂] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    exact ⟨Ioo t (t + δ t), mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hxt), hIoo t ht⟩
  set E := U \ O with hE
  have hpd : E.PairwiseDisjoint fun t => Ioo t (t + δ t) := by
    intro t ht t' ht' hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu hu'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ht'.2 (mem_biUnion ht.1 ⟨hlt, by linarith [hu.2, hu'.1]⟩)
    · exact ht.2 (mem_biUnion ht'.1 ⟨hlt, by linarith [hu.1, hu'.2]⟩)
  have hEc : E.Countable := hpd.countable_of_Ioo fun t ht => by linarith [hδ t ht.1]
  have hEnull : g.measure E = 0 := by
    have : E = ⋃ t ∈ E, ({t} : Set ℝ) := by simp
    rw [this, measure_biUnion_null_iff hEc]
    intro t ht
    rw [StieltjesFunction.measure_singleton, (hU t ht.1).1, sub_self, ENNReal.ofReal_zero]
  have hsub : U ⊆ O ∪ E := fun t ht => by
    by_cases h : t ∈ O
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  exact measure_mono_null hsub (measure_union_null hOnull hEnull)


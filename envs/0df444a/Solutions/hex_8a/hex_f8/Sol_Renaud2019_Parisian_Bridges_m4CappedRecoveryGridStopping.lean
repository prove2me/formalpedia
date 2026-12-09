-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4CappedRecoveryGridStopping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:39.372764+00:00
-- url     : https://prove2.me/submissions/c205ff9b-c64d-449a-a7ab-2f6dda03b78e

import Mathlib.Probability.Process.Stopping
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Cap the recovery time before forming finite grid nodes. The recovery
event remains measurable in the stopped history at every delayed node. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)))
    (m u : ℝ≥0) :
    ∃ hU : IsStoppingTime 𝓕
      (fun ω => (((min (T ω) (m:ℝ≥0∞)).toNNReal+u : ℝ≥0) : WithTop ℝ≥0)),
      MeasurableSet[hU.measurableSpace] {ω | T ω ≤ (m:ℝ≥0∞)} := by
  let S (ω : Ω) : ℝ≥0 := (min (T ω) (m:ℝ≥0∞)).toNNReal
  have hS0 (ω : Ω) : (S ω : WithTop ℝ≥0) = min (T ω : WithTop ℝ≥0) (m:WithTop ℝ≥0) :=
    ENNReal.coe_toNNReal (ne_of_lt ((min_le_right (T ω) (m:ℝ≥0∞)).trans_lt ENNReal.coe_lt_top))
  have hBelow (t : ℝ≥0) (ht : t < m) :
      {ω | (S ω : WithTop ℝ≥0) ≤ t} = {ω | T ω ≤ (t : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hS0]
    change min (T ω) (m : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔ T ω ≤ (t : ℝ≥0∞)
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge h) (lt_min (lt_of_not_ge hn) (ENNReal.coe_lt_coe.mpr ht))
    · intro h
      exact (min_le_left _ _).trans h
  have hAfter (t : ℝ≥0) (ht : m ≤ t) :
      {ω | (S ω : WithTop ℝ≥0) ≤ t} = univ := by
    apply Set.eq_univ_of_forall
    intro ω
    rw [Set.mem_ofPred_eq, hS0]
    exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr ht)
  have hs : IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0)) := by
    intro t
    by_cases h : m ≤ t
    · rw [hAfter t h]
      exact @MeasurableSet.univ Ω (𝓕 t)
    · rw [hBelow t (lt_of_not_ge h)]
      exact hT t
  have hU : IsStoppingTime 𝓕 (fun ω => ((S ω+u : ℝ≥0) : WithTop ℝ≥0)) := by
    intro t
    by_cases h : u ≤ t
    · have hset : {ω | ((S ω+u : ℝ≥0) : WithTop ℝ≥0) ≤ t} =
          {ω | (S ω : WithTop ℝ≥0) ≤ (t-u : ℝ≥0)} := by
        ext ω
        simp only [mem_setOf_eq,WithTop.coe_le_coe]
        exact le_tsub_iff_right h |>.symm
      rw [hset]
      exact 𝓕.mono (tsub_le_self : t-u ≤ t) _ (hs (t-u))
    · have hset : {ω | ((S ω+u : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ∅ := by
        ext ω
        simp only [mem_setOf_eq,WithTop.coe_le_coe,mem_empty_iff_false,iff_false]
        intro H
        exact h ((le_add_self).trans H)
      rw [hset]
      exact @MeasurableSet.empty Ω (𝓕 t)
  refine ⟨hU, ?_⟩
  apply (hs.measurableSpace_mono hU fun ω => WithTop.coe_le_coe.mpr (le_self_add))
  rw [hs.measurableSet]
  refine ⟨(le_iSup (fun t => 𝓕 t) m) _ (hT m), fun t => ?_⟩
  by_cases h : m ≤ t
  · rw [hAfter t h, inter_univ]
    exact 𝓕.mono h _ (hT m)
  · have ht := lt_of_not_ge h
    rw [hBelow t ht, inter_eq_right.mpr]
    · exact hT t
    · intro ω hω
      exact hω.trans (ENNReal.coe_le_coe.mpr ht.le)

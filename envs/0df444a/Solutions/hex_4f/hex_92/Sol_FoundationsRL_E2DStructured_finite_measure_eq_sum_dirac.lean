-- Prove2me | solution 1 for FoundationsRL.E2DStructured.finite_measure_eq_sum_dirac
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:33:32.418866+00:00
-- url     : https://prove2.me/submissions/46e60e7c-e17b-4f92-b963-f4cf670b3415

import Mathlib

open MeasureTheory
open scoped ENNReal

theorem solution {D : Type*} [MeasurableSpace D] [Fintype D] (μ : Measure D) :
    ∃ w : D → ℝ≥0∞, μ = ∑ e, w e • Measure.dirac e := by
  classical
  let r : D → D := fun e => @Classical.epsilon D ⟨e⟩ (fun x => x ∈ measurableAtom e)
  have hr_mem : ∀ e, r e ∈ measurableAtom e := fun e =>
    @Classical.epsilon_spec D (fun x => x ∈ measurableAtom e) ⟨e, mem_measurableAtom_self e⟩
  have hr_congr : ∀ e e', measurableAtom e = measurableAtom e' → r e = r e' := by
    intro e e' h
    show @Classical.epsilon D ⟨e⟩ (fun x => x ∈ measurableAtom e) =
      @Classical.epsilon D ⟨e'⟩ (fun x => x ∈ measurableAtom e')
    rw [h]
  have hatom_r : ∀ e, measurableAtom (r e) = measurableAtom e := fun e =>
    measurableAtom_eq_of_mem (hr_mem e)
  have hmeas : ∀ e : D, MeasurableSet (measurableAtom e) := fun e =>
    MeasurableSet.measurableAtom_of_countable e
  refine ⟨fun e => if r e = e then μ (measurableAtom e) else 0, ?_⟩
  ext S hS
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  let A : Finset D := Finset.univ.filter (fun e => r e = e ∧ e ∈ S)
  have hSeq : S = ⋃ e ∈ A, measurableAtom e := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨r x, ⟨hr_congr _ _ (hatom_r x), measurableAtom_subset hS hx (hr_mem x)⟩, ?_⟩
      rw [hatom_r]; exact mem_measurableAtom_self x
    · rintro ⟨e, ⟨_, he⟩, hxe⟩
      exact measurableAtom_subset hS he hxe
  have hdisj : (A : Set D).PairwiseDisjoint measurableAtom := by
    intro e he e' he' hne
    simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he he'
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    apply hne
    have h1 := measurableAtom_eq_of_mem hz
    have h2 := measurableAtom_eq_of_mem hz'
    rw [← he.1, ← he'.1]
    exact hr_congr _ _ (h1.symm.trans h2)
  have hμS : μ S = ∑ e ∈ A, μ (measurableAtom e) := by
    conv_lhs => rw [hSeq]
    exact measure_biUnion_finset hdisj (fun e _ => hmeas e)
  rw [hμS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : r e = e <;> by_cases h2 : e ∈ S <;> simp [h1, h2]

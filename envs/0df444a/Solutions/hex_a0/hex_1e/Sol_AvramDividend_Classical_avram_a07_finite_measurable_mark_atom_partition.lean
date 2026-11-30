-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_finite_measurable_mark_atom_partition
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:16:03.715645+00:00
-- url     : https://prove2.me/submissions/fda9a4f3-ba13-438d-9b45-f2c36c1fd5cd

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Fintype.EquivFin
open MeasureTheory Set

theorem solution
    {E : Type*} [MeasurableSpace E]
    (C : Set E) (hC : MeasurableSet C) (k : ℕ)
    (A : Fin k → Set E) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ (m : ℕ) (B : Fin m → Set E) (J : Fin k → Finset (Fin m)),
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ C) ∧
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, A i ∩ C = ⋃ j ∈ J i, B j) := by
  classical
  let e : (Fin k → Bool) ≃ Fin (Fintype.card (Fin k → Bool)) :=
    Fintype.equivFin (Fin k → Bool)
  let atom : (Fin k → Bool) → Set E :=
    fun σ => C ∩ ⋂ i : Fin k, if σ i = true then A i else (A i)ᶜ
  refine ⟨Fintype.card (Fin k → Bool), fun j => atom (e.symm j),
    fun i => Finset.univ.filter (fun j => e.symm j i = true), ?_, ?_, ?_, ?_⟩
  · intro j
    refine hC.inter (MeasurableSet.iInter fun i => ?_)
    split_ifs
    · exact hA i
    · exact (hA i).compl
  · intro j
    exact Set.inter_subset_left
  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hsym : e.symm j₁ ≠ e.symm j₂ := fun h => hne (e.symm.injective h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hsym
    have h1 := Set.mem_iInter.mp hx₁.2 i
    have h2 := Set.mem_iInter.mp hx₂.2 i
    cases hb1 : e.symm j₁ i <;> cases hb2 : e.symm j₂ i <;> simp_all
  · intro i
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, atom, Set.mem_iInter]
    constructor
    · rintro ⟨hxA, hxC⟩
      let σ : Fin k → Bool := fun l => decide (x ∈ A l)
      refine ⟨e σ, ?_, hxC, fun l => ?_⟩
      · simpa [σ] using decide_eq_true hxA
      · simp only [e.symm_apply_apply, σ]
        by_cases hl : x ∈ A l
        · simp [hl]
        · simp [hl]
    · rintro ⟨j, hji, hxC, hall⟩
      have hi := hall i
      rw [if_pos hji] at hi
      exact ⟨hi, hxC⟩

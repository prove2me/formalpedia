-- Prove2me | solution 1 for Kyprianou.Ch07.finiteFirstOccurrenceDisjointCoverV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:49:35.386825+00:00
-- url     : https://prove2.me/submissions/87ee274c-68f7-49d9-9a35-d0996d043853

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Nat.Find
open MeasureTheory Filter Set
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (n : ℕ) (H : Fin n → Set Ω) (hH : ∀ i, MeasurableSet (H i)) :
    let A (i : Fin n) := {w | w ∈ H i ∧ ∀ j < i, w ∉ H j}
    (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = ⋃ i, H i := by
  classical
  let A (i : Fin n) := {w | w ∈ H i ∧ ∀ j < i, w ∉ H j}
  change (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = ⋃ i, H i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have he : A i = H i ∩ ⋂ j : {j : Fin n // j < i}, (H j.val)ᶜ := by
      ext w
      simp [A]
    rw [he]
    exact (hH i).inter (MeasurableSet.iInter fun j => (hH j.val).compl)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  · ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.1⟩
    · rintro ⟨i, hi⟩
      let p (k : ℕ) := ∃ hk : k < n, w ∈ H ⟨k, hk⟩
      have hp : ∃ k, p k := ⟨i.val, i.isLt, hi⟩
      obtain ⟨hk, hw⟩ := Nat.find_spec hp
      refine ⟨⟨Nat.find hp,hk⟩, hw, ?_⟩
      intro j hj hmem
      exact (Nat.not_lt_of_ge (Nat.find_min' hp (show p j.val from ⟨j.isLt,hmem⟩))) hj


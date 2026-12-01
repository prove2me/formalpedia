-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.stratumSuffixIndepV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:24:22.486385+00:00
-- url     : https://prove2.me/submissions/e88f26b8-7b20-4aa1-b27c-03ab5e2bd806

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure Q]
    (P : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure P]
    (base : Ω → X) (M : Nat → Ω → NNReal)
    (hjoint : ∀ (n : Nat) (C : Fin n → Set NNReal) (B : Set X),
      (∀ i, MeasurableSet (C i)) → MeasurableSet B →
      Q {z | base z ∈ B ∧ ∀ i : Fin n, M (i : Nat) z ∈ C i}
        = P B * ∏ i : Fin n, Q {z | M (i : Nat) z ∈ C i})
    (hmarg : ∀ l1 l2 : Nat, ∀ S : Set NNReal, MeasurableSet S →
      Q {z | M l1 z ∈ S} = Q {z | M l2 z ∈ S})
    (j k : Nat) (B : Set X) (Ahead : Fin (j + 1) → Set NNReal) (A : Fin k → Set NNReal)
    (hB : MeasurableSet B) (hAhead : ∀ i, MeasurableSet (Ahead i))
    (hA : ∀ i, MeasurableSet (A i)) :
    Q {z | base z ∈ B ∧ (∀ i : Fin (j + 1), M (i : Nat) z ∈ Ahead i)
        ∧ (∀ i : Fin k, M (j + 1 + (i : Nat)) z ∈ A i)}
    = Q {z | base z ∈ B ∧ ∀ i : Fin (j + 1), M (i : Nat) z ∈ Ahead i}
      * ∏ i : Fin k, Q {z | M (i : Nat) z ∈ A i} := by
  set C : Fin ((j + 1) + k) → Set NNReal := Fin.append Ahead (fun i => A i) with hC
  have hCmeas : ∀ l, MeasurableSet (C l) := by
    intro l
    rw [hC]
    by_cases h : (l : Nat) < j + 1
    · have hl : l = Fin.castAdd k ⟨(l : Nat), h⟩ := Fin.ext rfl
      rw [hl, Fin.append_left]
      exact hAhead _
    · have hle : j + 1 ≤ (l : Nat) := le_of_not_gt h
      have hi : (l : Nat) - (j + 1) < k := by
        have hlt := l.isLt
        omega
      have hl : l = Fin.natAdd (j + 1) ⟨(l : Nat) - (j + 1), hi⟩ := by
        apply Fin.ext
        show (l : Nat) = j + 1 + ((l : Nat) - (j + 1))
        exact (Nat.add_sub_cancel' hle).symm
      rw [hl, Fin.append_right]
      exact hA _
  have hsetL : {z | base z ∈ B ∧ (∀ i : Fin (j + 1), M (i : Nat) z ∈ Ahead i)
        ∧ (∀ i : Fin k, M (j + 1 + (i : Nat)) z ∈ A i)}
      = {z | base z ∈ B ∧ ∀ l : Fin ((j + 1) + k), M (l : Nat) z ∈ C l} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hB, hhead, htail⟩
      refine ⟨hB, fun l => ?_⟩
      by_cases h : (l : Nat) < j + 1
      · have hl : l = Fin.castAdd k ⟨(l : Nat), h⟩ := Fin.ext rfl
        rw [hl, hC, Fin.append_left]
        exact hhead _
      · have hle : j + 1 ≤ (l : Nat) := le_of_not_gt h
        have hi : (l : Nat) - (j + 1) < k := by
          have hlt := l.isLt
          omega
        have hl : l = Fin.natAdd (j + 1) ⟨(l : Nat) - (j + 1), hi⟩ := by
          apply Fin.ext
          show (l : Nat) = j + 1 + ((l : Nat) - (j + 1))
          exact (Nat.add_sub_cancel' hle).symm
        rw [hl, hC, Fin.append_right]
        exact htail _
    · rintro ⟨hB, hall⟩
      refine ⟨hB, fun i => ?_, fun i => ?_⟩
      · have hh := hall (Fin.castAdd k i)
        rw [hC, Fin.append_left] at hh
        exact hh
      · have hh := hall (Fin.natAdd (j + 1) i)
        rw [hC, Fin.append_right] at hh
        exact hh
  have hJ := hjoint ((j + 1) + k) C B hCmeas hB
  have hJhead := hjoint (j + 1) Ahead B hAhead hB
  have hsplit : (∏ l : Fin ((j + 1) + k), Q {z | M (l : Nat) z ∈ C l})
      = (∏ i : Fin (j + 1), Q {z | M (i : Nat) z ∈ Ahead i})
        * ∏ i : Fin k, Q {z | M (i : Nat) z ∈ A i} := by
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl (fun i _ => by rw [hC, Fin.append_left]; rfl)
    · exact Finset.prod_congr rfl (fun i _ => by
        rw [hC, Fin.append_right]
        exact hmarg _ _ _ (hA i))
  rw [hsetL, hJ, hJhead, hsplit, mul_assoc]

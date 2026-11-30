-- Prove2me | solution 1 for PvsNP.greedy_prefix_pivots
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:26:32.619009+00:00
-- url     : https://prove2.me/submissions/72299262-58f7-421d-bc2a-8dbbe63b03ab

import Mathlib

set_option autoImplicit false

theorem solution {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (row : ℕ → V) (length : ℕ) :
    ∃ pivots : Finset ℕ,
      pivots.card ≤ Module.finrank F V ∧
      (∀ i, i ∈ pivots ↔ i < length ∧ row i ∉ Submodule.span F (row '' Set.Iio i)) ∧
      ∀ j ≤ length, Submodule.span F (row '' {i | i < j ∧ i ∈ pivots}) =
        Submodule.span F (row '' Set.Iio j) := by
  classical
  let before (n : ℕ) := Submodule.span F (row '' Set.Iio n)
  let pivot (i : ℕ) : Prop := row i ∉ before i
  let chosen (n : ℕ) := (Finset.range n).filter pivot
  have chosen_mem (n i : ℕ) : i ∈ chosen n ↔ i < n ∧ pivot i := by
    simp [chosen]
  have prefix_le (m n : ℕ) (h : m ≤ n) : before m ≤ before n := by
    exact Submodule.span_mono (Set.image_mono (fun _ hi => lt_of_lt_of_le hi h))
  have row_mem (n i : ℕ) (h : i < n) : row i ∈ before n :=
    Submodule.subset_span ⟨i, h, rfl⟩
  have count (n : ℕ) : (chosen n).card ≤ Module.finrank F (before n) := by
    induction n with
    | zero => simp [chosen]
    | succ n ih =>
        have ascending := prefix_le n (n + 1) (Nat.le_succ n)
        by_cases active : pivot n
        · have proper : before n < before (n + 1) :=
            lt_of_le_of_ne ascending (fun same => active (same.symm ▸ row_mem (n + 1) n (Nat.lt_succ_self n)))
          have increase := Submodule.finrank_lt_finrank_of_lt proper
          have added : (chosen (n + 1)).card = (chosen n).card + 1 := by
            simp [chosen, Finset.range_add_one, Finset.filter_insert, active]
          omega
        · have unchanged : (chosen (n + 1)).card = (chosen n).card := by
            simp [chosen, Finset.range_add_one, Finset.filter_insert, active]
          rw [unchanged]
          exact ih.trans (Submodule.finrank_mono ascending)
  let keep (n : ℕ) := Submodule.span F (row '' {i | i < n ∧ pivot i})
  have keep_le (m n : ℕ) (h : m ≤ n) : keep m ≤ keep n := by
    apply Submodule.span_mono
    exact Set.image_mono (fun _ hi => ⟨lt_of_lt_of_le hi.1 h, hi.2⟩)
  have spanning (n : ℕ) : keep n = before n := by
    refine le_antisymm (Submodule.span_mono (Set.image_mono (fun _ hi => hi.1))) ?_
    induction n with
    | zero =>
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        exact (Nat.not_lt_zero i hi).elim
    | succ n ih =>
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with earlier | rfl
        · exact keep_le n (n + 1) (Nat.le_succ n) (ih (row_mem n i earlier))
        · by_cases active : pivot i
          · exact Submodule.subset_span ⟨i, ⟨Nat.lt_succ_self i, active⟩, rfl⟩
          · exact keep_le i (i + 1) (Nat.le_succ i) (ih (not_not.mp active))
  refine ⟨chosen length, (count length).trans (Submodule.finrank_le _), chosen_mem length, ?_⟩
  intro j within
  have relevant : {i | i < j ∧ i ∈ chosen length} = {i | i < j ∧ pivot i} := by
    ext i
    simp only [Set.mem_ofPred_eq, chosen_mem]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_lt_of_le h.1 within, h.2⟩⟩
  rw [relevant]
  exact spanning j

#print axioms solution

-- Prove2me | solution 1 for FiniteIterateRange.stabilization_bound
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T19:05:35.709805+00:00
-- url     : https://prove2.me/submissions/2e667b41-4489-4eed-b27c-81aaf2eaaf57

import Mathlib

open Function Set

namespace FiniteIterateRange

variable {α : Type*} [Fintype α]

private theorem orbit_repetition (f : α → α) (x : α) :
    ∃ i j : Fin (Fintype.card α + 1), i < j ∧ f^[i.val] x = f^[j.val] x := by
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => f^[i.val] x) (by simp)
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, heq⟩
  · exact ⟨j, i, hji, heq.symm⟩

/-- At depth at least the size of the state space minus one, the image consists of
exactly the periodic points. -/
private theorem range_iterate_eq_periodicPts (f : α → α) (m : ℕ)
    (hm : Fintype.card α - 1 ≤ m) : range (f^[m]) = periodicPts f := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    obtain ⟨i, j, hij, heq⟩ := orbit_repetition f x
    have hij' : i.val < j.val := hij
    have hj : j.val ≤ Fintype.card α := Nat.le_of_lt_succ j.isLt
    have hi : i.val ≤ m := by omega
    have hp : IsPeriodicPt f (j.val - i.val) (f^[i.val] x) := by
      change f^[j.val - i.val] (f^[i.val] x) = f^[i.val] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hij'.le]
      exact heq.symm
    have hL := (bijOn_periodicPts f).mapsTo.iterate (m - i.val)
      (mk_mem_periodicPts (by omega) hp)
    rwa [← iterate_add_apply, Nat.sub_add_cancel hi] at hL
  · intro y hy
    obtain ⟨x, _, hx⟩ := (bijOn_periodicPts f).surjOn.iterate m hy
    exact ⟨x, hx⟩

/-- At a stable depth a target can be reached exactly when it contains a periodic point. -/
private theorem exists_iterate_mem_iff (f : α → α) (s : Set α) (m : ℕ)
    (hm : Fintype.card α - 1 ≤ m) :
    (∃ x, f^[m] x ∈ s) ↔ (s ∩ periodicPts f).Nonempty := by
  have hr := range_iterate_eq_periodicPts f m hm
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f^[m] x, hx, hr ▸ mem_range_self x⟩
  · rintro ⟨y, hy, hp⟩
    obtain ⟨x, rfl⟩ : y ∈ range (f^[m]) := hr.symm ▸ hp
    exact ⟨x, hy⟩

/-- Existence of an iterate landing in the target at every depth is equivalent to
the target meeting the periodic locus. -/
private theorem all_depths_preimage_iff (f : α → α) (s : Set α) :
    (∀ m : ℕ, ∃ x, f^[m] x ∈ s) ↔ (s ∩ periodicPts f).Nonempty := by
  constructor
  · intro h
    exact (exists_iterate_mem_iff f s _ le_rfl).mp (h _)
  · rintro ⟨y, hy, hp⟩ m
    obtain ⟨x, _, rfl⟩ := (bijOn_periodicPts f).surjOn.iterate m hp
    exact ⟨x, hy⟩

/-- The bound is sharp for every positive state-space size. -/
private theorem exists_range_iterate_ne_periodicPts (n m : ℕ) (hm : m < n) :
    ∃ f : Fin (n + 1) → Fin (n + 1), range (f^[m]) ≠ periodicPts f := by
  let f (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have hcomp (j : ℕ) (x : Fin (n + 1)) : (f^[j] x).val = x.val - j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', show (f (f^[j] x)).val = (f^[j] x).val - 1 from rfl, ih]
      omega
  let x : Fin (n + 1) := ⟨n, Nat.lt_succ_self _⟩
  refine ⟨f, ?_⟩
  intro he
  have hp : f^[m] x ∈ periodicPts f := he ▸ mem_range_self x
  obtain ⟨j, hj, hfixed⟩ := hp
  have heq : (f^[j] (f^[m] x)).val = (f^[m] x).val := congrArg Fin.val hfixed.eq
  rw [hcomp j, hcomp m] at heq
  change (n - m) - j = n - m at heq
  omega

private theorem stabilization_bound {α : Type*} [Fintype α] (f : α → α) :
    (∀ m : ℕ, Fintype.card α - 1 ≤ m → Set.range (f^[m]) = Function.periodicPts f) ∧
    (∀ n m : ℕ, m < n →
      ∃ g : Fin (n + 1) → Fin (n + 1), Set.range (g^[m]) ≠ Function.periodicPts g) :=
  ⟨fun m hm => range_iterate_eq_periodicPts f m hm, exists_range_iterate_ne_periodicPts⟩

end FiniteIterateRange

theorem solution {α : Type*} [Fintype α] (f : α → α) :
    (∀ m : ℕ, Fintype.card α - 1 ≤ m → Set.range (f^[m]) = Function.periodicPts f) ∧
    (∀ n m : ℕ, m < n →
      ∃ g : Fin (n + 1) → Fin (n + 1), Set.range (g^[m]) ≠ Function.periodicPts g) :=
  FiniteIterateRange.stabilization_bound f

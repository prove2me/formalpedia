-- Prove2me | solution 1 for Sublemma.MO.mo_412023
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:28.169805+00:00
-- url     : https://prove2.me/submissions/6861905e-27e9-429e-b93a-6e936a07b18a

import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

set_option autoImplicit false

theorem solution : ∀ (G : Type*) [CommGroup G] (k : ℕ), 1 ≤ k → ∀ x : G,
    x ∈ derivedSeries G k ↔ x = 1 := by
  intro G _ k hk x
  constructor
  · intro hx
    have hbot : ∀ n : ℕ, 1 ≤ n → derivedSeries G n = ⊥ := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      induction m with
      | zero =>
        rw [derivedSeries_succ, derivedSeries_zero, eq_bot_iff]
        rw [Subgroup.commutator_le]
        intro a _ b _
        rw [Subgroup.mem_bot, commutatorElement_def]
        rw [mul_comm a b]
        group
      | succ m ih =>
        rw [derivedSeries_succ, ih (by omega), Subgroup.commutator_bot_left]
    rw [hbot k hk, Subgroup.mem_bot] at hx
    exact hx
  · rintro rfl
    exact Subgroup.one_mem _

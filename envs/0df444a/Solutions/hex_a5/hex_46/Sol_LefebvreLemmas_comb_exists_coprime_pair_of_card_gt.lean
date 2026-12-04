-- Prove2me | solution 1 for LefebvreLemmas.comb_exists_coprime_pair_of_card_gt
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:36:58.54276+00:00
-- url     : https://prove2.me/submissions/cdfd89da-a475-4a74-9466-dd9c58a0d66b

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n)) (hcard : n < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Nat.Coprime a b := by
  have hc : (Finset.Icc 1 n).card < S.card := by simpa using hcard
  have hmaps : Set.MapsTo (fun x => (x + 1) / 2) (S : Set ℕ) (Finset.Icc 1 n : Set ℕ) := by
    intro x hx
    have := Finset.mem_Icc.mp (hS hx)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  rcases (by omega : y = x + 1 ∨ x = y + 1) with h | h
  · subst h
    simp [Nat.coprime_self_add_right]
  · subst h
    exact (by simp [Nat.coprime_self_add_right] : Nat.Coprime y (y + 1)).symm

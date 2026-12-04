-- Prove2me | solution 1 for LefebvreLemmas.comb_exists_pair_sum_two_mul_add_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:52.497905+00:00
-- url     : https://prove2.me/submissions/0f34f7de-f020-4158-a2e7-a8fcb779ff2a

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n)) (hcard : n < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a + b = 2 * n + 1 := by
  have hc : (Finset.Icc 1 n).card < S.card := by simpa using hcard
  -- the pairs {k, 2n+1-k} are the fibres of x ↦ min x (2n+1-x)
  have hmaps : Set.MapsTo (fun x => min x (2 * n + 1 - x)) (S : Set ℕ) (Finset.Icc 1 n : Set ℕ) := by
    intro x hx
    have := Finset.mem_Icc.mp (hS hx)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have hx' := Finset.mem_Icc.mp (hS hx)
  have hy' := Finset.mem_Icc.mp (hS hy)
  exact ⟨x, hx, y, hy, hxy, by omega⟩

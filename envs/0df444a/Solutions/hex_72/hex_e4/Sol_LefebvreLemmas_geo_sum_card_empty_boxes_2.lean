-- Prove2me | solution 2 for LefebvreLemmas.geo_sum_card_empty_boxes
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:50:08.334232+00:00
-- url     : https://prove2.me/submissions/336a8e41-da9e-4f00-9cfa-6cff1681c91b

import Mathlib

set_option autoImplicit false

theorem solution (n m : ℕ) :
    ∑ f : Fin n → Fin m, (Finset.univ.filter (fun j => ∀ i, f i ≠ j)).card = m * (m - 1) ^ n := by
  have hj : ∀ j : Fin m,
      (Finset.univ.filter (fun f : Fin n → Fin m => ∀ i, f i ≠ j)).card = (m - 1) ^ n := by
    intro j
    have : Finset.univ.filter (fun f : Fin n → Fin m => ∀ i, f i ≠ j) =
        Fintype.piFinset (fun _ => Finset.univ.erase j) := by
      ext f; simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, hj]
  simp

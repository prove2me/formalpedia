-- Prove2me | solution 1 for LefebvreLemmas.geo_sum_card_empty_boxes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:10.73041+00:00
-- url     : https://prove2.me/submissions/a154099b-4657-40c9-b3e5-48bd371269be

import Mathlib

set_option autoImplicit false
theorem solution (n m : ℕ) :
    ∑ f : Fin n → Fin m, (Finset.univ.filter (fun j => ∀ i, f i ≠ j)).card = m * (m - 1) ^ n := by
  classical
  have count (j : Fin m) : (Finset.univ.filter (fun f : Fin n → Fin m => ∀ i, f i ≠ j)).card = (m-1)^n := by
    have he : Finset.univ.filter (fun f : Fin n → Fin m => ∀ i, f i ≠ j) = Fintype.piFinset (fun _ : Fin n => Finset.univ.erase j) := by
      ext f
      simp [Fintype.mem_piFinset]
    rw [he]
    simp
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, count]
  simp

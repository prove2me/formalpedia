-- Prove2me | solution 1 for MinModulusMission.weak_crossing_seven_eighths_example
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T21:49:58.877909+00:00
-- url     : https://prove2.me/submissions/af73044d-f4ae-4cf0-8826-45d0756a205a

import Mathlib

theorem solution :
    ∃ F : Finset (Finset (Fin 3) × Finset (Fin 3)),
      (∀ r ∈ F, Disjoint r.1 r.2 ∧ r.1.Nonempty ∧ r.2.card ≤ r.1.card + 1) ∧
      (∀ r ∈ F, ∀ s ∈ F, r ≠ s →
        (r.1.card : ℤ) - r.2.card ≤ (s.1.card : ℤ) - s.2.card → (r.2 ∩ s.1).Nonempty) ∧
      ((Finset.univ : Finset (Finset (Fin 3))).filter
        (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card = 7 := by
  refine ⟨{({0}, ∅), ({1}, {0}), ({2}, {0, 1})}, ?_⟩
  norm_num <;> decide +kernel

#print axioms solution

-- Prove2me | solution 1 for C89cBilinearRefinement.thm_finite_N_k6_collision_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:32:07.304424+00:00
-- url     : https://prove2.me/submissions/d452e18a-fc5c-4a7b-b354-e7e65b28a771

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (N : Nat) (hN : N ≥ 6) :
    N ^ 6 ≤ N * (N - 1) * (N - 2) * (N - 3) * (N - 4) * (N - 5) + 15 * N ^ 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 6 := ⟨N - 6, by omega⟩
  have h_sub : k + 6 - 1 = k + 5 ∧ k + 6 - 2 = k + 4 ∧ k + 6 - 3 = k + 3 ∧
               k + 6 - 4 = k + 2 ∧ k + 6 - 5 = k + 1 := by omega
  rw [h_sub.1, h_sub.2.1, h_sub.2.2.1, h_sub.2.2.2.1, h_sub.2.2.2.2]
  have h_id : (k + 6) ^ 6 + (85 * k ^ 4 + 1815 * k ^ 3 + 14584 * k ^ 2 + 52308 * k + 70704)
            = (k + 6) * (k + 5) * (k + 4) * (k + 3) * (k + 2) * (k + 1) + 15 * (k + 6) ^ 5 := by
    grind
  omega

-- Prove2me | solution 1 for LefebvreVariations.stable_roommates_four_agents_unsolvable
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:42:03.832673+00:00
-- url     : https://prove2.me/submissions/abcbb937-72e1-4127-9d7f-4826af5ee1ce

import Mathlib

/-- ranks: agents 0,1,2 rank each other cyclically, everybody ranks agent 3 last -/
def rk : Fin 4 → Fin 4 → ℕ := ![![3, 0, 1, 2], ![1, 3, 0, 2], ![0, 1, 3, 2], ![0, 1, 2, 3]]

theorem solution :
    ∃ r : Fin 4 → Fin 4 → ℕ,
      (∀ i j k, j ≠ i → k ≠ i → r i j = r i k → j = k) ∧
      ¬ ∃ μ : Equiv.Perm (Fin 4), (∀ i, μ i ≠ i) ∧ (∀ i, μ (μ i) = i) ∧
        ∀ i j, j ≠ i → j ≠ μ i → ¬ (r i j < r i (μ i) ∧ r j i < r j (μ j)) :=
  ⟨rk, by decide +kernel, by decide +kernel⟩

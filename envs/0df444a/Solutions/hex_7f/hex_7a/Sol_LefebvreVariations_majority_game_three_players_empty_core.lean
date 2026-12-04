-- Prove2me | solution 1 for LefebvreVariations.majority_game_three_players_empty_core
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:30:38.13424+00:00
-- url     : https://prove2.me/submissions/f56fbd53-6d5e-4336-b026-5edeecf16578

import Mathlib

set_option autoImplicit false

theorem solution :
    ¬ ∃ x : Fin 3 → ℝ, ∑ i, x i = 1 ∧ (∀ i, 0 ≤ x i) ∧ ∀ i j, i ≠ j → 1 ≤ x i + x j := by
  rintro ⟨x, hsum, -, hpair⟩
  rw [Fin.sum_univ_three] at hsum
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  linarith

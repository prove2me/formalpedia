-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_pos_exists
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:02:04.109388+00:00
-- url     : https://prove2.me/submissions/708914fb-800b-48e4-ba89-0a0bad679e33

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < cardFinAux P k hk → ∃ x : Fin n, P x = true
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, hk, h => by
    dsimp [cardFinAux] at h
    cases hp : P ⟨k, hk⟩
    · rw [hp] at h
      exact solution P k (Nat.le_of_succ_le hk) h
    · exact ⟨⟨k, hk⟩, hp⟩

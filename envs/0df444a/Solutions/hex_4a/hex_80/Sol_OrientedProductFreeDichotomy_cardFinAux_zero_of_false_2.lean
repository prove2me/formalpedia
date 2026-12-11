-- Prove2me | solution 2 for OrientedProductFreeDichotomy.cardFinAux_zero_of_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:02:38.006705+00:00
-- url     : https://prove2.me/submissions/4d73270c-2d26-4698-80cc-f5f028598c83

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool)
    (h : ∀ x : Fin n, P x = false) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp [cardFinAux]
    rw [h ⟨k, hk⟩]
    exact solution P h k (Nat.le_of_succ_le hk)

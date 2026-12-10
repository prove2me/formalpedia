-- Prove2me | solution 2 for OrientedProductFreeDichotomy.cardFinAux_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:44:30.803338+00:00
-- url     : https://prove2.me/submissions/3a4a870c-5229-4263-a572-d4e0988c8320

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ x : Fin n, P x = Q x) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk = cardFinAux Q k hk
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp [cardFinAux]
    rw [h ⟨k, hk⟩, solution P Q h k (Nat.le_of_succ_le hk)]

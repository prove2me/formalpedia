-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_update_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:03:44.863754+00:00
-- url     : https://prove2.me/submissions/edde4c81-bd5c-4d66-a057-10420c5d0c88

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_3e.hex_a6.Thm_OrientedProductFreeDichotomy_ite_eq_right_of

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) :
    ∀ (k : Nat) (hk : k ≤ n), k ≤ i.val →
      cardFinAux (updateFin P i v) k hk = cardFinAux P k hk
  | 0, _, _ => rfl
  | k + 1, hk, hki => by
    have hne : (⟨k, hk⟩ : Fin n) ≠ i := by
      intro heq
      have hval : k = i.val := congrArg Fin.val heq
      have hlt : k < k := hval ▸ hki
      exact Nat.lt_irrefl k hlt
    dsimp [cardFinAux, updateFin]
    rw [ite_eq_right_of hne]
    rw [solution P i v k (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hki)]

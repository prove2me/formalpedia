-- Prove2me | solution 2 for OrientedProductFreeDichotomy.cardFin_update
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:04:24.284591+00:00
-- url     : https://prove2.me/submissions/73fcb284-49f8-44f7-97b8-e02056265eee

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_19.hex_de.Thm_OrientedProductFreeDichotomy_cardFinAux_update_lt

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) :
    cardFin (updateFin P i v) + boolToNat (P i) =
      cardFin P + boolToNat v :=
  cardFinAux_update_lt P i v n (Nat.le_refl n) i.isLt

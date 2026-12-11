-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_disjoint_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:06:15.946907+00:00
-- url     : https://prove2.me/submissions/759fdec2-a044-40b3-9ea8-422ee1d584cf

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_c7.hex_0b.Thm_OrientedProductFreeDichotomy_cardFinAux_disjoint_add

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P Q : Fin n → Bool)
    (hDisj : ∀ x : Fin n, P x = true → Q x = false) :
    cardFin (fun x => P x || Q x) = cardFin P + cardFin Q :=
  cardFinAux_disjoint_add P Q hDisj n (Nat.le_refl n)

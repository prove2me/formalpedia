-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:45:19.127672+00:00
-- url     : https://prove2.me/submissions/e0097d36-eb73-4acc-ad4b-b9269cf4cddc

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_48.hex_38.Thm_OrientedProductFreeDichotomy_cardFinAux_congr

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ x : Fin n, P x = Q x) : cardFin P = cardFin Q :=
  cardFinAux_congr P Q h n (Nat.le_refl n)

-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_le_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:47:13.030196+00:00
-- url     : https://prove2.me/submissions/be564e49-1f82-41dc-8196-c59379d203ee

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_09.hex_71.Thm_OrientedProductFreeDichotomy_cardFinAux_le

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) : cardFin P ≤ n :=
  cardFinAux_le P n (Nat.le_refl n)

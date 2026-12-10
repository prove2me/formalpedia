-- Prove2me | solution 1 for OrientedProductFreeDichotomy.swapFin_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:48:34.998679+00:00
-- url     : https://prove2.me/submissions/5026bbdc-c35e-44d4-a026-63d3f0320934

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : x = b <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

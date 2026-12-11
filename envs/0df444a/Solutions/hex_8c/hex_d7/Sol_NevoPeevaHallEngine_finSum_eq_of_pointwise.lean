-- Prove2me | solution 1 for NevoPeevaHallEngine.finSum_eq_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:51:41.877016+00:00
-- url     : https://prove2.me/submissions/e50a46bd-2ef4-42e1-bdf0-553f62bee1b8

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (f g : Fin n → Int),
      (∀ i : Fin n, f i = g i) → finSum n f = finSum n g := by
  intro n f g h
  have : f = g := funext h
  rw [this]

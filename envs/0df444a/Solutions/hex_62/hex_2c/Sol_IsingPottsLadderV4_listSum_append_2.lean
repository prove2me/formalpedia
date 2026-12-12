-- Prove2me | solution 2 for IsingPottsLadderV4.listSum_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:42:34.920805+00:00
-- url     : https://prove2.me/submissions/76bebec3-51c6-4adc-b692-98a8b2fecaa8

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution {α : Type} (f : α → Int) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.cons_append, listSum, ih]; omega

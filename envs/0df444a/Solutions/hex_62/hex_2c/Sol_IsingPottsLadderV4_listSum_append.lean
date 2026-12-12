-- Prove2me | solution 1 for IsingPottsLadderV4.listSum_append
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:42:29.997618+00:00
-- url     : https://prove2.me/submissions/f95be5d8-d36d-48bf-9982-d9df54788ed5

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution {α : Type} (f : α → Int) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp only [List.nil_append, listSum, Int.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, listSum, ih, Int.add_assoc]

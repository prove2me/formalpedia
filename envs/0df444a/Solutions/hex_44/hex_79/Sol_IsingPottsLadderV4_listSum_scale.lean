-- Prove2me | solution 1 for IsingPottsLadderV4.listSum_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:43:02.871377+00:00
-- url     : https://prove2.me/submissions/b91b138f-2760-4d22-b8a6-7030a7c234c3

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    listSum (fun x => c * f x) xs = c * listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum, ih]; grind

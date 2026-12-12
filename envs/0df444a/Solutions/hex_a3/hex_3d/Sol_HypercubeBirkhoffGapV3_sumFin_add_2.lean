-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:29:43.120645+00:00
-- url     : https://prove2.me/submissions/d9daca46-103b-4ca6-b9a7-204dd8bfcfa1

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i + g i) m = sumFin f m + sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; omega

-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:28:21.24554+00:00
-- url     : https://prove2.me/submissions/8f2270d2-765d-49a9-80de-86065d8ce16a

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i + g i) m = sumFin f m + sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; ring

-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:28:18.413475+00:00
-- url     : https://prove2.me/submissions/3f541eb0-a57a-4a9f-bab1-d88e7fadb35c

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i - g i) m = sumFin f m - sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; ring

-- Prove2me | solution 1 for AllRLorentzKKTHamming.int_mul4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:42:17.08971+00:00
-- url     : https://prove2.me/submissions/98b16235-8309-44d5-a1ca-620dc84c22bf

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

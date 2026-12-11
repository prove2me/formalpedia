-- Prove2me | solution 1 for AllRLorentzKKTHamming.int_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:42:00.073712+00:00
-- url     : https://prove2.me/submissions/21cc8dc8-d9c4-4200-a1b8-df482e7ef04c

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm b a]
  omega

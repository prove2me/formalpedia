-- Prove2me | solution 1 for AllRLorentzKKTHamming.int_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:41:48.739396+00:00
-- url     : https://prove2.me/submissions/a63e7e9f-980a-489a-9cce-d5b41888d003

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm b a]
  omega

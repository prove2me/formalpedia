-- Prove2me | solution 1 for BraidLogConcavityCore.cayley_hamilton_A_11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:08:22.771174+00:00
-- url     : https://prove2.me/submissions/8720c4e9-9715-457a-8d13-e6af972fa58c

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (x : Int) : x * x - (1 + x) * x + x = 0 := by
  rw [Int.add_mul, Int.one_mul]; omega

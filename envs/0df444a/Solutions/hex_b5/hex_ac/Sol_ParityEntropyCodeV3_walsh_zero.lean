-- Prove2me | solution 1 for ParityEntropyCodeV3.walsh_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:56:52.169915+00:00
-- url     : https://prove2.me/submissions/fa5d3ae6-2bd5-4f9b-9b17-bcf1a63b3ae9

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n x : Nat) : walsh n 0 x = 1 := by
  induction n with
  | zero => simp [walsh]
  | succ k ih => simp [walsh, ih]

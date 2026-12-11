-- Prove2me | solution 2 for ParityEntropyCodeV3.xor_top_bit_high
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:42:02.388126+00:00
-- url     : https://prove2.me/submissions/51ff85b7-f8de-4282-8932-7d36894d7a69

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_15.hex_b4.Thm_ParityEntropyCodeV3_xor_top_bit_low

open ParityEntropyCodeV3

theorem solution (k x : Nat) (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ (1 <<< k) = x := by
  rw [← xor_top_bit_low k x hx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

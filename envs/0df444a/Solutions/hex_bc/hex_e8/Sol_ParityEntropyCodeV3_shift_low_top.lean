-- Prove2me | solution 1 for ParityEntropyCodeV3.shift_low_top
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:56:25.265628+00:00
-- url     : https://prove2.me/submissions/6b3245dd-4ea7-49eb-9bd9-c21caa874704

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n x : Nat) (hx : x < 2 ^ n) :
    (x >>> n) % 2 = 0 := by
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt hx]

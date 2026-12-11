-- Prove2me | solution 1 for ParityEntropyCodeV3.shift_add_pow2_top
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:56:08.524104+00:00
-- url     : https://prove2.me/submissions/77df5068-cbb3-4dfa-b57d-2831ee7431ab

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n x : Nat) (hx : x < 2 ^ n) :
    ((x + 2 ^ n) >>> n) % 2 = 1 := by
  simp only [Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have h1 : (x + 2 ^ n) / 2 ^ n = 1 := by
    have hq : x / 2 ^ n = 0 := Nat.div_eq_of_lt hx
    have : (x + 1 * 2 ^ n) / 2 ^ n = x / 2 ^ n + 1 := Nat.add_mul_div_right x 1 hpos
    simpa [hq] using this
  rw [h1]

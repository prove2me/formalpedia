-- Prove2me | solution 1 for ParityEntropyCodeV3.shift_add_pow2_low
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:55:56.912613+00:00
-- url     : https://prove2.me/submissions/ab45dc3c-b30b-403c-9bab-14a70026c21b

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n x j : Nat) (hj : j < n) :
    ((x + 2 ^ n) >>> j) % 2 = (x >>> j) % 2 := by
  simp only [Nat.shiftRight_eq_div_pow]
  have hdiv : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have heven : 2 ^ (n - j) % 2 = 0 := by
    have hge : n - j = (n - j - 1) + 1 := by omega
    rw [hge, Nat.pow_succ]; omega
  rw [hdiv, Nat.add_mul_div_left _ _ hpos]
  omega

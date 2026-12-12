-- Prove2me | solution 2 for WalshScramble.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:37:44.539089+00:00
-- url     : https://prove2.me/submissions/f05f11cd-7531-4a45-a5da-20cb5079924c

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_01.hex_67.Thm_WalshScramble_binom_eq_zero_of_lt

open WalshScramble

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom]
    rw [ih, binom_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]

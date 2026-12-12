-- Prove2me | solution 1 for WalshScramble.testBit_add_pow2_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:36:20.591353+00:00
-- url     : https://prove2.me/submissions/522c5945-92ea-4a42-ab04-07901cf89857

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_64.hex_fc.Thm_WalshScramble_testBit_eq_mod2

open WalshScramble

theorem solution (a m : Nat) (ha : a < 2 ^ m) :
    Nat.testBit (2 ^ m + a) m = true := by
  rw [testBit_eq_mod2]
  have hdiv : (2 ^ m + a) / 2 ^ m = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt ha]
  rw [hdiv]
  rfl

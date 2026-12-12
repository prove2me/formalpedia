-- Prove2me | solution 1 for WalshScramble.testBit_eq_mod2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:35:02.132709+00:00
-- url     : https://prove2.me/submissions/b5d979c5-abd3-4a37-9d50-d5b28df7bae1

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (n j : Nat) :
    Nat.testBit n j = ((n / 2 ^ j) % 2 == 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ j) % 2 with
  | zero => rfl
  | succ r =>
    have hr : r = 0 := by
      have : (n / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    subst hr
    rfl

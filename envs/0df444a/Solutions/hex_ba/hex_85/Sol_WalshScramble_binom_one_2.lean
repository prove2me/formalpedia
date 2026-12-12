-- Prove2me | solution 2 for WalshScramble.binom_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:38:01.110476+00:00
-- url     : https://prove2.me/submissions/715f8eec-97f3-47df-a7a3-8227b13cdaf3

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom]
    rw [ih]
    omega

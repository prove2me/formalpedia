-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm3_two_cycle_gram_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:48:01.935462+00:00
-- url     : https://prove2.me/submissions/ae8c58b4-8067-4eaa-85fb-2df9db823563

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    3 * (a * b) + a + b - 1 + (a - 1) * (b - 1) = 4 * (a * b) := by
  have hmul : (a - 1) * (b - 1) + a + b = a * b + 1 := by
    have ha1 : a = (a - 1) + 1 := by omega
    have hb1 : b = (b - 1) + 1 := by omega
    calc
      (a - 1) * (b - 1) + a + b
          = (a - 1) * (b - 1) + ((a - 1) + 1) + ((b - 1) + 1) := by rw [← ha1, ← hb1]
      _   = ((a - 1) + 1) * ((b - 1) + 1) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
      _   = a * b + 1 := by rw [← ha1, ← hb1]
  omega

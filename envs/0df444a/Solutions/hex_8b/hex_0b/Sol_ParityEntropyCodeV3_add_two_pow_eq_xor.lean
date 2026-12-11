-- Prove2me | solution 1 for ParityEntropyCodeV3.add_two_pow_eq_xor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:01:03.292402+00:00
-- url     : https://prove2.me/submissions/cbec8413-df14-4283-a0e3-d6ab02e34214

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem xor_low_aux (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (1 <<< k) = x + 2 ^ k := by
  have h := Nat.two_pow_add_eq_or_of_lt hx 1
  rw [Nat.mul_one] at h
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_comm, h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem solution (k x : Nat) (hx : x < 2 ^ k) :
    x + 2 ^ k = x ^^^ (1 <<< k) := (xor_low_aux k x hx).symm

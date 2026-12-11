-- Prove2me | solution 1 for ParityEntropyCodeV3.xor_top_bit_high
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T14:00:55.054215+00:00
-- url     : https://prove2.me/submissions/d05e2c1a-8ecb-4f31-b4c4-2d4f42a44c65

import Init.Data.Nat.Bitwise.Lemmas

private theorem p2m_xor_pow_eq_add (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (2 ^ k) = x + 2 ^ k := by
  rw [← Nat.or_two_pow_eq_add_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    simp [Nat.testBit_lt_two_pow hx]
  · simp [h]

theorem solution (k x : Nat) (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ (1 <<< k) = x := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, ← p2m_xor_pow_eq_add k x hx,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

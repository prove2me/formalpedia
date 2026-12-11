-- Prove2me | solution 2 for ParityEntropyCodeV3.walsh_mul_eq_xor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:03:32.883527+00:00
-- url     : https://prove2.me/submissions/671c37fe-8dad-4151-8b8e-4ccfcc74fb3f

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
open ParityEntropyCodeV3

theorem spin_sq (x j : Nat) : spinBit x j * spinBit x j = 1 := by
  unfold spinBit; split <;> simp

theorem solution (n S T x : Nat) :
    walsh n S x * walsh n T x = walsh n (S ^^^ T) x := by
  induction n with
  | zero => simp [walsh]
  | succ m ih =>
    simp only [walsh]
    have hx : ((S ^^^ T) >>> m) % 2 = ((S >>> m) % 2 + (T >>> m) % 2) % 2 := by
      rw [Nat.shiftRight_xor_distrib]
      simp [Nat.xor_mod_two_eq]
    have sq := spin_sq x m
    rw [← ih]
    simp only [beq_iff_eq, hx]
    split_ifs <;> first | omega | skip
    all_goals first | (linear_combination (walsh m S x * walsh m T x) * sq) | ring

-- Prove2me | solution 1 for HarmonicFrameUncertainty.geomSum_symm_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:41:44.192058+00:00
-- url     : https://prove2.me/submissions/d521024c-17cd-4c8a-86b0-d82df13fd93c

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (a b : Nat) :
    ∀ n : Nat, geomSum a b (n + 1) = a * geomSum a b n + b ^ (n + 1)
  | 0 => by simp [geomSum]
  | n + 1 => by
    have ih := solution a b n
    change a ^ (n + 2) + b * geomSum a b (n + 1) = a * (a ^ (n + 1) + b * geomSum a b n) + b ^ (n + 2)
    rw [ih, Nat.mul_add, Nat.mul_add]
    have t1 : a ^ (n + 2) = a * a ^ (n + 1) := by
      rw [Nat.pow_succ a (n + 1), Nat.mul_comm]
    have t2 : b * (a * geomSum a b n) = a * (b * geomSum a b n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm b a, Nat.mul_assoc]
    have t3 : b * b ^ (n + 1) = b ^ (n + 2) := by
      rw [Nat.pow_succ b (n + 1), Nat.mul_comm]
    omega

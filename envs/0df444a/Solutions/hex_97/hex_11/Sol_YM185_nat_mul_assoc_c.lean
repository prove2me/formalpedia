-- Prove2me | solution 1 for YM185.nat_mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:47:22.690372+00:00
-- url     : https://prove2.me/submissions/cc922870-50eb-4ad5-9a3d-b68fdcba785c

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => exact Eq.trans (Nat.mul_zero (a * b)) (Nat.mul_zero b ▸ (Nat.mul_zero a).symm)
  | succ k ih =>
    have h1 : (a * b) * Nat.succ k = (a * b) * k + a * b := Nat.mul_succ (a * b) k
    have h2 : a * (b * Nat.succ k) = a * (b * k) + a * b :=
      Eq.trans (congrArg (a * ·) (Nat.mul_succ b k)) (Nat.mul_add a (b * k) b)
    exact Eq.trans h1 (Eq.trans (congrArg (· + a * b) ih) h2.symm)

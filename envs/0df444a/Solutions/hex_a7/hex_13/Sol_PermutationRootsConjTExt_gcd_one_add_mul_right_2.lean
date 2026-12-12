-- Prove2me | solution 2 for PermutationRootsConjTExt.gcd_one_add_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:14:06.05205+00:00
-- url     : https://prove2.me/submissions/b95b0b8b-ae1c-41d0-b028-7d94a87a1f52

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution (i q : Nat) : Nat.gcd (1 + i * q) q = 1 := by
  induction i with
  | zero => simp
  | succ k ih =>
      have h : 1 + (k + 1) * q = (1 + k * q) + q := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [h, Nat.gcd_add_self_left, ih]

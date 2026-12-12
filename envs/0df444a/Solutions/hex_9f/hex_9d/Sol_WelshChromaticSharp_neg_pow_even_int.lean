-- Prove2me | solution 1 for WelshChromaticSharp.neg_pow_even_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:07:28.599512+00:00
-- url     : https://prove2.me/submissions/1e2062bb-ab5b-4f94-b495-24a86a85ac5c

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution (x : Int) (k : Nat) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    have h2 : ∀ u : Int, u * (-x) * (-x) = u * x * x := by
      intro u
      rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc]
    exact h2 (x ^ (2 * k))

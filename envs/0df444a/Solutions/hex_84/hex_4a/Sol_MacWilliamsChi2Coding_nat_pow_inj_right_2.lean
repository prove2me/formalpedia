-- Prove2me | solution 2 for MacWilliamsChi2Coding.nat_pow_inj_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:36:20.342576+00:00
-- url     : https://prove2.me/submissions/bb3e2e2b-87ea-4d15-af3a-10ffa19469f2

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (q a b : Nat) (hq : 2 ≤ q) (h : q ^ a = q ^ b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ m =>
      have hge : q ≤ q ^ (m + 1) := by
        have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
        have h2 : q ^ (m + 1) = q ^ m * q := Nat.pow_succ q m
        have h3 : 1 * q ≤ q ^ m * q := Nat.mul_le_mul_right q h1
        omega
      simp at h
      omega
  | succ m ih =>
    cases b with
    | zero =>
      have hge : q ≤ q ^ (m + 1) := by
        have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
        have h2 : q ^ (m + 1) = q ^ m * q := Nat.pow_succ q m
        have h3 : 1 * q ≤ q ^ m * q := Nat.mul_le_mul_right q h1
        omega
      simp at h
      omega
    | succ r =>
      have h1 : q ^ m * q = q ^ r * q := by simpa [Nat.pow_succ] using h
      have h2 : q ^ m = q ^ r := Nat.eq_of_mul_eq_mul_right (by omega) h1
      exact congrArg Nat.succ (ih r h2)

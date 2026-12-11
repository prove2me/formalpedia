-- Prove2me | solution 2 for YM183.nat_le_of_mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:43:30.332725+00:00
-- url     : https://prove2.me/submissions/22793f02-e31d-42bf-b100-f37fc62f4c58

import Theorems.hex_e9.hex_29.Thm_YM183_nat_le_of_add_right_c

open YM183

theorem solution (d a b : Nat) (hd : 0 < d) (h : d * a ≤ d * b) : a ≤ b := by
  cases d with
  | zero => cases hd
  | succ k =>
    induction a generalizing b with
    | zero => exact Nat.zero_le b
    | succ a' ih =>
      cases b with
      | zero =>
        rw [Nat.mul_zero, Nat.mul_succ, Nat.add_succ] at h
        cases h
      | succ b' =>
        rw [Nat.mul_succ, Nat.mul_succ] at h
        exact Nat.succ_le_succ (ih b' (nat_le_of_add_right_c (Nat.succ k * a') (Nat.succ k * b') (Nat.succ k) h))

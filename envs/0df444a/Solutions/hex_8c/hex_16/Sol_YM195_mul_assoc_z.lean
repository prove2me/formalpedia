-- Prove2me | solution 1 for YM195.mul_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:33:50.723511+00:00
-- url     : https://prove2.me/submissions/01437256-8514-499a-bf9d-d4d99b941d8f

import Theorems.hex_ce.hex_e1.Thm_YM195_mul_add_z

open YM195

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    calc
      (a * b) * Nat.succ k = (a * b) * k + a * b := rfl
      _ = a * (b * k) + a * b := congrArg (· + a * b) ih
      _ = a * (b * k + b) := (mul_add_z a (b * k) b).symm

-- Prove2me | solution 1 for YM190.mul_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:49:13.832546+00:00
-- url     : https://prove2.me/submissions/27ca85d9-9629-439b-96bc-9a18a71b6d32

import Theorems.hex_84.hex_25.Thm_YM190_add_assoc_c

open YM190

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change a * (b + k) + a = a * b + (a * k + a)
    rw [ih, add_assoc_c]

-- Prove2me | solution 1 for Airr_9AJRYP.mul_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:27:23.654667+00:00
-- url     : https://prove2.me/submissions/2dc3a983-6264-494f-af31-e05fcb6283b5

import Theorems.hex_a1.hex_76.Thm_Airr_9AJRYP_add_assoc_z

open Airr_9AJRYP

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    calc
      a * (b + (k + 1)) = a * ((b + k) + 1) := rfl
      _ = a * (b + k) + a := rfl
      _ = (a * b + a * k) + a := congrArg (· + a) ih
      _ = a * b + (a * k + a) := add_assoc_z (a * b) (a * k) a
      _ = a * b + a * (k + 1) := rfl

-- Prove2me | solution 1 for Airr_9AJRYP.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:09:59.395417+00:00
-- url     : https://prove2.me/submissions/ca28ee74-6fd3-47cf-ab7e-3d74202d8d49

import Theorems.hex_b8.hex_f8.Thm_Airr_9AJRYP_succ_add_z

open Airr_9AJRYP

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (Nat.zero_add a).symm
  | succ k ih =>
    calc
      a + (k + 1) = (a + k) + 1 := rfl
      _ = (k + a) + 1 := congrArg (· + 1) ih
      _ = (k + 1) + a := (succ_add_z k a).symm

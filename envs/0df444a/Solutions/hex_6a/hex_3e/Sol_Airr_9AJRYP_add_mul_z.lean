-- Prove2me | solution 1 for Airr_9AJRYP.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:31:00.651656+00:00
-- url     : https://prove2.me/submissions/1de2b0fc-4a58-4b41-aad1-18e7d737637b

import Theorems.hex_a1.hex_76.Thm_Airr_9AJRYP_add_assoc_z
import Theorems.hex_a3.hex_0f.Thm_Airr_9AJRYP_add_comm_z

open Airr_9AJRYP

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    calc
      (a + b) * (k + 1) = (a + b) * k + (a + b) := rfl
      _ = (a * k + b * k) + (a + b) := congrArg (· + (a + b)) ih
      _ = a * k + (b * k + (a + b)) := add_assoc_z (a * k) (b * k) (a + b)
      _ = a * k + ((b * k + a) + b) := congrArg (a * k + ·) (add_assoc_z (b * k) a b).symm
      _ = a * k + ((a + b * k) + b) := congrArg (fun x => a * k + (x + b)) (add_comm_z (b * k) a)
      _ = a * k + (a + (b * k + b)) := congrArg (a * k + ·) (add_assoc_z a (b * k) b)
      _ = (a * k + a) + (b * k + b) := (add_assoc_z (a * k) a (b * k + b)).symm
      _ = a * (k + 1) + b * (k + 1) := rfl

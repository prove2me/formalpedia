-- Prove2me | solution 1 for Airr_9H3VM3.two_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:59:03.306747+00:00
-- url     : https://prove2.me/submissions/4b1ba787-8958-46aa-9155-38b4c3ce24ad

import Theorems.hex_ea.hex_f3.Thm_Airr_9H3VM3_add_comm_z

open Airr_9H3VM3

theorem solution (k : Nat) : 2 * k = k + k := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    calc
      2 * (m + 1) = 2 * m + 2 := rfl
      _ = (m + m) + 2 := congrArg (· + 2) ihm
      _ = ((m + m) + 1) + 1 := rfl
      _ = (m + (m + 1)) + 1 := rfl
      _ = ((m + 1) + m) + 1 := congrArg (· + 1) (add_comm_z m (m + 1))
      _ = (m + 1) + (m + 1) := rfl

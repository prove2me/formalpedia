-- Prove2me | solution 1 for Airr_8XVA1F.mul_le_mul_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:41:43.279941+00:00
-- url     : https://prove2.me/submissions/8b140993-1305-4d55-a764-ed6f1bbd8508

import Theorems.hex_43.hex_d3.Thm_Airr_8XVA1F_le_add_right_z
import Theorems.hex_b1.hex_78.Thm_Airr_8XVA1F_le_trans_z

open Airr_8XVA1F

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih =>
    have hstep : c * m ≤ c * m + c := le_add_right_z (c * m) c
    exact le_trans_z ih hstep

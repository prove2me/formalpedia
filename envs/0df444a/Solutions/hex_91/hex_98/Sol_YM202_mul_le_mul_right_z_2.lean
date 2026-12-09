-- Prove2me | solution 2 for YM202.mul_le_mul_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:22:14.648077+00:00
-- url     : https://prove2.me/submissions/9e69c275-06eb-4c10-b6f7-fbb5df700ae7

import Theorems.hex_4a.hex_bf.Thm_YM202_add_le_add_z

open YM202

theorem solution {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by
  induction c with
  | zero => exact Nat.le.refl
  | succ m ih => exact add_le_add_z ih h

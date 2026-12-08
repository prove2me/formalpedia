-- Prove2me | solution 1 for YM195.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:20:05.216586+00:00
-- url     : https://prove2.me/submissions/b3f8c220-3adc-48a7-8eda-fdc0b280274f

import Theorems.hex_d3.hex_a6.Thm_YM195_succ_add_z
import Theorems.hex_f2.hex_03.Thm_YM195_zero_add_z

open YM195

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (zero_add_z a).symm
  | succ k ih =>
    exact Eq.trans (congrArg Nat.succ ih) (succ_add_z k a).symm

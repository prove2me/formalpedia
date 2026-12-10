-- Prove2me | solution 1 for YM227.mul_le_mul_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:22:32.562219+00:00
-- url     : https://prove2.me/submissions/0bc06ef9-465d-46e9-a58e-34c5f5e7bc03

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_f6.hex_dd.Thm_YM227_add_le_add_z
import Theorems.hex_0f.hex_ae.Thm_YM227_le_refl_z
import Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z
import Theorems.hex_01.hex_cf.Thm_YM227_zero_mul_z

open YM227

theorem solution (k : Nat) {a b : Nat} (h : a <= b) : k * a <= k * b := by
  induction k with
  | zero =>
    rw [zero_mul_z, zero_mul_z]
    exact le_refl_z 0
  | succ m ih =>
    rw [succ_mul_z m a, succ_mul_z m b]
    exact add_le_add_z ih h

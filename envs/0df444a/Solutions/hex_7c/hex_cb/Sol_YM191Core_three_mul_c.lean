-- Prove2me | solution 1 for YM191Core.three_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:35:11.751055+00:00
-- url     : https://prove2.me/submissions/e98e416b-062e-40f9-8f21-ee8dc8d7d048

import Theorems.hex_67.hex_ef.Thm_YM191Core_right_distrib_c
import Theorems.hex_60.hex_a0.Thm_YM191Core_succ_mul_c
import Theorems.hex_0e.hex_dc.Thm_YM191Core_two_mul_c
import Theorems.hex_d0.hex_3e.Thm_YM191Core_zero_add_c
import Theorems.hex_9b.hex_fe.Thm_YM191Core_zero_mul_c

open YM191Core

theorem solution (z : Nat) : 3 * z = z + z + z := by
  calc 3 * z = 2 * z + 1 * z := right_distrib_c 2 1 z
    _ = z + z + z := by rw [two_mul_c, succ_mul_c, zero_mul_c, zero_add_c]

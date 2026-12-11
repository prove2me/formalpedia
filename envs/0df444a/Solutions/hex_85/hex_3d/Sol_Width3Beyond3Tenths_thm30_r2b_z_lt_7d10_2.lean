-- Prove2me | solution 2 for Width3Beyond3Tenths.thm30_r2b_z_lt_7d10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:27:55.01812+00:00
-- url     : https://prove2.me/submissions/0403c90d-b240-414a-b887-4baa366ab415

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_31.hex_c2.Thm_Width3Beyond3Tenths_mul_left_comm
import Theorems.hex_28.hex_57.Thm_Width3Beyond3Tenths_mul_scale_const

open Width3Beyond3Tenths

theorem solution
    (S d z : Int) (_hS : 0 < S) (hd0 : 0 < d) (hd : 10000 * d ≤ 3045 * S) (hzd : z ≤ d)
    (hzineq : z * (2 * S - d - z) ≤ d * S) :
    10 * z < 7 * d := by
  by_cases h : 7 * d ≤ 10 * z
  · have hfac : (10 * z) * (20 * S - 10 * d - 10 * z) - (7 * d) * (20 * S - 17 * d) =
        (10 * z - 7 * d) * (20 * S - 17 * d - 10 * z) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [mul_scale_const 10 20 z S, mul_scale_const 10 10 z d, mul_scale_const 10 10 z z,
          mul_scale_const 7 20 d S, mul_scale_const 7 17 d d,
          mul_scale_const 10 17 z d, mul_scale_const 7 10 d z, Int.mul_comm d z]
      omega
    have hp := Int.mul_nonneg (by omega : 0 ≤ 10 * z - 7 * d) (by omega : 0 ≤ 20 * S - 17 * d - 10 * z)
    have hgt : 0 < d * (40 * S - 119 * d) := Int.mul_pos hd0 (by omega)
    have e1 : d * (40 * S - 119 * d) = (7 * d) * (20 * S - 17 * d) - 100 * (d * S) := by
      rw [Int.mul_sub, Int.mul_sub, mul_left_comm d 40 S, mul_left_comm d 119 d,
          mul_scale_const 7 20 d S, mul_scale_const 7 17 d d]
      omega
    have h100 : (10 * z) * (20 * S - 10 * d - 10 * z) = 100 * (z * (2 * S - d - z)) := by
      have : 20 * S - 10 * d - 10 * z = 10 * (2 * S - d - z) := by omega
      rw [this, mul_scale_const 10 10 z (2 * S - d - z)]
      rfl
    omega
  · omega

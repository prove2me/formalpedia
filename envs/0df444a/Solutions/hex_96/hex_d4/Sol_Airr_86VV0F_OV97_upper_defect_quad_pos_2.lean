-- Prove2me | solution 2 for Airr_86VV0F.OV97.upper_defect_quad_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:46:31.568035+00:00
-- url     : https://prove2.me/submissions/12532f16-0723-4308-bd3c-837dd3d8fb9e

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_1d.hex_b1.Thm_Airr_86VV0F_OV97_sq_nonneg

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) (hm : 2 ≤ m) (hmn : m ≤ n - 2) :
    0 < 6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m := by
  let k : Int := n - m - 2
  have hk : 0 ≤ k := by omega
  have hm2 : 0 ≤ m - 2 := by omega
  have hid : 6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m =
      6 * (k * k) + 3 * (k * (m - 2)) + 23 * k + 10 := by
    have hn : n = k + m + 2 := by omega
    have hnn : n * n = k * k + 2 * (k * m) + 4 * k + m * m + 4 * m + 4 := by
      rw [hn, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_comm m k]; omega
    have hmn_eq : m * n = k * m + m * m + 2 * m := by
      rw [hn, Int.mul_add, Int.mul_add, Int.mul_comm m k]; omega
    have hkm2 : k * (m - 2) = k * m - 2 * k := by rw [Int.mul_sub]; omega
    rw [hnn, hmn_eq, hkm2, hn]; omega
  rw [hid]
  have t1 : 0 ≤ 6 * (k * k) := Int.mul_nonneg (by decide) (sq_nonneg k)
  have t2 : 0 ≤ 3 * (k * (m - 2)) := Int.mul_nonneg (by decide) (Int.mul_nonneg hk hm2)
  omega

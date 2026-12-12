-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.muirhead_degree4_partition_lattice_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:41:33.604551+00:00
-- url     : https://prove2.me/submissions/76137221-010a-4b20-bfc1-29f6eb7aa967

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let m400 := 2 * (x ^ 4 + y ^ 4 + z ^ 4);
    let m310 := x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3;
    let m220 := 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2);
    let m211 := 2 * x * y * z * (x + y + z);
    m400 - m310 = (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 + (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2
        + (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 ∧
    m310 ≤ m400 ∧
    m310 - m220 = x * y * (x - y) ^ 2 + y * z * (y - z) ^ 2 + z * x * (z - x) ^ 2 ∧
    m220 ≤ m310 ∧
    m220 - m211 = x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 ∧
    m211 ≤ m220 := by
  dsimp only
  have h1 : 2 * (x ^ 4 + y ^ 4 + z ^ 4)
        - (x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3)
      = (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 + (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2
        + (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 := by grind
  have h2 : (x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3)
        - 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)
      = x * y * (x - y) ^ 2 + y * z * (y - z) ^ 2 + z * x * (z - x) ^ 2 := by grind
  have h3 : 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) - 2 * x * y * z * (x + y + z)
      = x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 := by grind
  have q1 : 0 ≤ (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 :=
    Int.mul_nonneg (by have := sq_nonneg_int x; have := sq_nonneg_int y; have := Int.mul_nonneg hx hy; omega) (sq_nonneg_int _)
  have q2 : 0 ≤ (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2 :=
    Int.mul_nonneg (by have := sq_nonneg_int y; have := sq_nonneg_int z; have := Int.mul_nonneg hy hz; omega) (sq_nonneg_int _)
  have q3 : 0 ≤ (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 :=
    Int.mul_nonneg (by have := sq_nonneg_int z; have := sq_nonneg_int x; have := Int.mul_nonneg hz hx; omega) (sq_nonneg_int _)
  have r1 : 0 ≤ x * y * (x - y) ^ 2 := Int.mul_nonneg (Int.mul_nonneg hx hy) (sq_nonneg_int _)
  have r2 : 0 ≤ y * z * (y - z) ^ 2 := Int.mul_nonneg (Int.mul_nonneg hy hz) (sq_nonneg_int _)
  have r3 : 0 ≤ z * x * (z - x) ^ 2 := Int.mul_nonneg (Int.mul_nonneg hz hx) (sq_nonneg_int _)
  have s1 : 0 ≤ x ^ 2 * (y - z) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have s2 : 0 ≤ y ^ 2 * (z - x) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have s3 : 0 ≤ z ^ 2 * (x - y) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  exact ⟨h1, by omega, h2, by omega, h3, by omega⟩

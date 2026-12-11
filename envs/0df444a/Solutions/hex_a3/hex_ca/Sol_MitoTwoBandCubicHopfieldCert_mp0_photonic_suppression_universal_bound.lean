-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.mp0_photonic_suppression_universal_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:25:41.293991+00:00
-- url     : https://prove2.me/submissions/6c9daf3c-3b65-4e20-b7c5-30e2d4d613db

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution (x y A1 A2 : Int)
    (hx : 0 < x) (hy : 0 < y) (hA1 : 0 < A1) (hA2 : 0 < A2) :
    (3 * (if A1 <= A2 then A1 else A2) + A1 + A2) * (x * x) * (y * y) <
      (A1 * (y * y) + A2 * (x * x)) * ((x + y) * (x + y)) := by
  have hxy : 0 < x + y := by omega
  have hx2 : 0 < x * x := Int.mul_pos hx hx
  have hy2 : 0 < y * y := Int.mul_pos hy hy
  have hsum2 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
    omega
  have hlt_x : x * x < (x + y) * (x + y) := by
    have hxy_pos : 0 < x * y := Int.mul_pos hx hy
    omega
  have hlt_y : y * y < (x + y) * (x + y) := by
    have hxy_pos : 0 < x * y := Int.mul_pos hx hy
    omega
  by_cases hle : x <= y
  · -- x <= y => 2*x <= x + y => 4*x^2 <= (x+y)^2
    have h2x : 2 * x <= x + y := by omega
    have h4x2 : 4 * (x * x) <= (x + y) * (x + y) := by
      have hm1 : (2 * x) * (2 * x) <= (2 * x) * (x + y) :=
        Int.mul_le_mul_of_nonneg_left h2x (by omega)
      have hm2 : (2 * x) * (x + y) <= (x + y) * (x + y) :=
        Int.mul_le_mul_of_nonneg_right h2x (by omega)
      have h4 : (2 * x) * (2 * x) = 4 * (x * x) := by ac_rfl
      omega
    have ht1 : 4 * A1 * (x * x) * (y * y) <= A1 * (y * y) * ((x + y) * (x + y)) := by
      have hm := Int.mul_le_mul_of_nonneg_left h4x2 (Int.mul_nonneg (by omega) (by omega) : 0 <= A1 * (y * y))
      have hL : A1 * (y * y) * (4 * (x * x)) = 4 * A1 * (x * x) * (y * y) := by ac_rfl
      omega
    have ht2 : A2 * (x * x) * (y * y) < A2 * (x * x) * ((x + y) * (x + y)) :=
      Int.mul_lt_mul_of_pos_left hlt_y (Int.mul_pos hA2 hx2)
    have hexp :
        (A1 * (y * y) + A2 * (x * x)) * ((x + y) * (x + y)) =
        A1 * (y * y) * ((x + y) * (x + y)) + A2 * (x * x) * ((x + y) * (x + y)) := by
      rw [Int.add_mul]
    have hmin_le : 3 * (if A1 <= A2 then A1 else A2) + A1 + A2 <= 4 * A1 + A2 := by
      split <;> omega
    have hmul_min :
        (3 * (if A1 <= A2 then A1 else A2) + A1 + A2) * (x * x) * (y * y) <=
        (4 * A1 + A2) * (x * x) * (y * y) := by
      have hm := Int.mul_le_mul_of_nonneg_right hmin_le (Int.mul_nonneg (by omega) (by omega) : 0 <= (x * x) * (y * y))
      simpa [Int.mul_assoc] using hm
    have h41 : (4 * A1 + A2) * (x * x) * (y * y) =
        4 * A1 * (x * x) * (y * y) + A2 * (x * x) * (y * y) := by
      rw [Int.add_mul, Int.add_mul]
    omega
  · -- y < x => 2*y <= x + y => 4*y^2 <= (x+y)^2
    have h2y : 2 * y <= x + y := by omega
    have h4y2 : 4 * (y * y) <= (x + y) * (x + y) := by
      have hm1 : (2 * y) * (2 * y) <= (2 * y) * (x + y) :=
        Int.mul_le_mul_of_nonneg_left h2y (by omega)
      have hm2 : (2 * y) * (x + y) <= (x + y) * (x + y) :=
        Int.mul_le_mul_of_nonneg_right h2y (by omega)
      have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by ac_rfl
      omega
    have ht2 : 4 * A2 * (x * x) * (y * y) <= A2 * (x * x) * ((x + y) * (x + y)) := by
      have hm := Int.mul_le_mul_of_nonneg_left h4y2 (Int.mul_nonneg (by omega) (by omega) : 0 <= A2 * (x * x))
      have hL : A2 * (x * x) * (4 * (y * y)) = 4 * A2 * (x * x) * (y * y) := by ac_rfl
      omega
    have ht1 : A1 * (x * x) * (y * y) < A1 * (y * y) * ((x + y) * (x + y)) := by
      have hm := Int.mul_lt_mul_of_pos_left hlt_x (Int.mul_pos hA1 hy2)
      have hL : A1 * (y * y) * (x * x) = A1 * (x * x) * (y * y) := by ac_rfl
      omega
    have hexp :
        (A1 * (y * y) + A2 * (x * x)) * ((x + y) * (x + y)) =
        A1 * (y * y) * ((x + y) * (x + y)) + A2 * (x * x) * ((x + y) * (x + y)) := by
      rw [Int.add_mul]
    have hmin_le : 3 * (if A1 <= A2 then A1 else A2) + A1 + A2 <= A1 + 4 * A2 := by
      split <;> omega
    have hmul_min :
        (3 * (if A1 <= A2 then A1 else A2) + A1 + A2) * (x * x) * (y * y) <=
        (A1 + 4 * A2) * (x * x) * (y * y) := by
      have hm := Int.mul_le_mul_of_nonneg_right hmin_le (Int.mul_nonneg (by omega) (by omega) : 0 <= (x * x) * (y * y))
      simpa [Int.mul_assoc] using hm
    have h14 : (A1 + 4 * A2) * (x * x) * (y * y) =
        A1 * (x * x) * (y * y) + 4 * A2 * (x * x) * (y * y) := by
      rw [Int.add_mul, Int.add_mul]
    omega

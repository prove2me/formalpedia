-- Prove2me | solution 1 for RectangularKroneckerSharp.sharp_pole_gap_case1_one_nonscalar
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:58:30.858453+00:00
-- url     : https://prove2.me/submissions/bdd522de-11b8-4505-a807-0656a9b6dd12

import Theorems.hex_4e.hex_cd.Thm_RectangularKroneckerSharp_sq_sub_int

open RectangularKroneckerSharp

theorem solution (m k A dimV : Int)
    (hm : m ≥ 4) (hk1 : k ≥ 1) (hkm : k ≤ m - 1)
    (hV : dimV ≤ (m - k) * (m * m))
    (hA : A ≥ (m - k) * (m - k) + k) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + 2 * (m * m) - 3)) ≥
    m * m - 2 * m + 2 := by
  have h1 : (m - k) * (m * m) = m * (m * m) - k * (m * m) := Int.sub_mul m k (m * m)
  have h2 : (m - k) * (m - k) = m * m - 2 * (m * k) + k * k := sq_sub_int m k
  have hquad : m * m - 2 * m ≥ 8 := by
    have hsq : (m - 1) * (m - 1) = m * m - 2 * m + 1 := by
      have := sq_sub_int m 1; omega
    have hge9 : (m - 1) * (m - 1) ≥ 3 * 3 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have hstep1 : (k - 1) * (m * m - 2 * m) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hstep2 : k * k ≥ 1 := Int.mul_le_mul hk1 hk1 (by omega) (by omega)
  have hexp : (k - 1) * (m * m - 2 * m) = k * (m * m) - 2 * (m * k) - (m * m - 2 * m) := by
    rw [Int.sub_mul, Int.mul_sub, Int.one_mul]
    have e : k * (2 * m) = 2 * (m * k) := by
      rw [Int.mul_comm k (2 * m), Int.mul_assoc 2 m k]
    omega
  have _ := hkm
  omega

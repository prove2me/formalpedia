-- Prove2me | solution 2 for NoncommutativeTraceGeometry.pair_ratio_kantorovich_harmonic_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:15:45.829272+00:00
-- url     : https://prove2.me/submissions/87af552a-7af2-4b77-9174-3ce1b2382001

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (m M x y : Int) (hm : 0 < m) (hxm : m ≤ x) (hxM : x ≤ M) (hym : m ≤ y) (hyM : y ≤ M) :
    2 * m * M * (x ^ 2 + y ^ 2) ≤ (m ^ 2 + M ^ 2) * (2 * x * y) := by
  have hid :
      (m ^ 2 + M ^ 2) * (2 * x * y) - 2 * m * M * (x ^ 2 + y ^ 2)
        = 2 * ((M * x - m * y) * (M * y - m * x)) := by
    grind
  have h1 : m * y ≤ M * x := by
    have hmy : m * y ≤ m * M := Int.mul_le_mul_of_nonneg_left hyM (by omega)
    have hMx : m * M ≤ M * x := by
      have hM : 0 ≤ M := by omega
      have := Int.mul_le_mul_of_nonneg_left hxm hM
      grind
    omega
  have h2 : m * x ≤ M * y := by
    have hmx : m * x ≤ m * M := Int.mul_le_mul_of_nonneg_left hxM (by omega)
    have hMy : m * M ≤ M * y := by
      have hM : 0 ≤ M := by omega
      have := Int.mul_le_mul_of_nonneg_left hym hM
      grind
    omega
  have hprod : 0 ≤ (M * x - m * y) * (M * y - m * x) := Int.mul_nonneg (by omega) (by omega)
  omega

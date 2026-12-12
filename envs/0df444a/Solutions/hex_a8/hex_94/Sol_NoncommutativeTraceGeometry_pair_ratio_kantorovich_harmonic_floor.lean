-- Prove2me | solution 1 for NoncommutativeTraceGeometry.pair_ratio_kantorovich_harmonic_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:14:05.836258+00:00
-- url     : https://prove2.me/submissions/f636083f-3d08-48d0-be1b-d3b625ec8c52

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (m M x y : Int) (hm : 0 < m) (hxm : m ≤ x) (hxM : x ≤ M) (hym : m ≤ y) (hyM : y ≤ M) :
    2 * m * M * (x ^ 2 + y ^ 2) ≤ (m ^ 2 + M ^ 2) * (2 * x * y) := by
  have h1 : 0 ≤ M * x - m * y := by nlinarith
  have h2 : 0 ≤ M * y - m * x := by nlinarith
  nlinarith [mul_nonneg h1 h2]

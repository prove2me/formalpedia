-- Prove2me | solution 1 for NoncommutativeTraceGeometry.gt_weierstrass_term_strict_convexity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:19:32.792497+00:00
-- url     : https://prove2.me/submissions/b2f6b040-9884-4cb2-a415-3a76f7c1f525

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (u a b : Int) (hu : 0 ≤ u) (ha : 0 < a) (hab : a < b) :
    (u + a) ^ 2 < (u + b) ^ 2 := by
  have hid : (u + b) ^ 2 - (u + a) ^ 2 = (b - a) * (2 * u + a + b) := by grind
  have hpos : 0 < (b - a) * (2 * u + a + b) := Int.mul_pos (by omega) (by omega)
  omega

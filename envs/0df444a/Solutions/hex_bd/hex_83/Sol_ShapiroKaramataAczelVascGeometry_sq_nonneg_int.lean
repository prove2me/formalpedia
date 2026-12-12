-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:12:50.09052+00:00
-- url     : https://prove2.me/submissions/b22b11bd-9a02-475a-beee-022086b00162

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (x : Int) : 0 ≤ x ^ 2 := by
  have e : x ^ 2 = x * x := by grind
  rw [e]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

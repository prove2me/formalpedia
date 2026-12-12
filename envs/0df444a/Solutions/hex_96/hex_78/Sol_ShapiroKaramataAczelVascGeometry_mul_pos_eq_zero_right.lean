-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.mul_pos_eq_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:12:54.168304+00:00
-- url     : https://prove2.me/submissions/21b34103-924f-419e-959a-59161260ba17

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution {a b : Int} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h
  · omega
  · exact h

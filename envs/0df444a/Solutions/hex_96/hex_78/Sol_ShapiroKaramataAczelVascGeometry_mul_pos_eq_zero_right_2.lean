-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.mul_pos_eq_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:13:44.17984+00:00
-- url     : https://prove2.me/submissions/b1e22c0e-5f5c-4228-b4da-c264ef99a8d5

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution {a b : Int} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · exact absurd h (Int.mul_ne_zero (by omega) hb)

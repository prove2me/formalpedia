-- Prove2me | solution 2 for NoncommutativeTraceGeometry.sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:15:17.839207+00:00
-- url     : https://prove2.me/submissions/6dcbb95f-5b1e-4f55-bbc8-62ed0fe18e60

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution {a : Int} (ha : 0 < a) : 0 < a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  exact Int.mul_pos ha ha

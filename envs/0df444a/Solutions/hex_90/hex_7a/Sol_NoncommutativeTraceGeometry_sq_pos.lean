-- Prove2me | solution 1 for NoncommutativeTraceGeometry.sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:13:33.652235+00:00
-- url     : https://prove2.me/submissions/d3c0f3bc-da0c-4402-99c1-fdb948815573

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution {a : Int} (ha : 0 < a) : 0 < a ^ 2 := by positivity

-- Prove2me | solution 1 for NoncommutativeTraceGeometry.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:13:01.337429+00:00
-- url     : https://prove2.me/submissions/94d9f778-07b9-4110-85b4-4ba48f95c355

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution (a : Int) : 0 ≤ a ^ 2 := by positivity

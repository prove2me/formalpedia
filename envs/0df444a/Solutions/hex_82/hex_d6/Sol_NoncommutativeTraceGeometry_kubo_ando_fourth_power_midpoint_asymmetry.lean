-- Prove2me | solution 1 for NoncommutativeTraceGeometry.kubo_ando_fourth_power_midpoint_asymmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:16:53.40106+00:00
-- url     : https://prove2.me/submissions/b518225b-7602-4c14-af07-0c77565618d0

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution (s u : Int) :
    (s ^ 2 + u ^ 2) ^ 2 + 4 * s ^ 2 * u ^ 2 - 4 * s * u * (s ^ 2 + u ^ 2) = (s - u) ^ 4 ∧
    0 ≤ (s ^ 2 + u ^ 2) ^ 2 + 4 * s ^ 2 * u ^ 2 - 4 * s * u * (s ^ 2 + u ^ 2) := by
  have h : (s ^ 2 + u ^ 2) ^ 2 + 4 * s ^ 2 * u ^ 2 - 4 * s * u * (s ^ 2 + u ^ 2) = (s - u) ^ 4 := by ring
  exact ⟨h, by rw [h]; positivity⟩

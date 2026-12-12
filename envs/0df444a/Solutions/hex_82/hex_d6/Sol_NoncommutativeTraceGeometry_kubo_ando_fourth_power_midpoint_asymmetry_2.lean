-- Prove2me | solution 2 for NoncommutativeTraceGeometry.kubo_ando_fourth_power_midpoint_asymmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:21:25.465985+00:00
-- url     : https://prove2.me/submissions/cf97dd3f-7af6-47bc-b55d-dd49571842a6

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_d9.hex_45.Thm_NoncommutativeTraceGeometry_pow4_nonneg

open NoncommutativeTraceGeometry

theorem solution (s u : Int) :
    (s ^ 2 + u ^ 2) ^ 2 + 4 * s ^ 2 * u ^ 2 - 4 * s * u * (s ^ 2 + u ^ 2) = (s - u) ^ 4 ∧
    0 ≤ (s ^ 2 + u ^ 2) ^ 2 + 4 * s ^ 2 * u ^ 2 - 4 * s * u * (s ^ 2 + u ^ 2) := by
  have hid : (s ^ 2 + u ^ 2) ^ 2 + 4 * s ^ 2 * u ^ 2 - 4 * s * u * (s ^ 2 + u ^ 2) = (s - u) ^ 4 := by
    grind
  have h4 : 0 ≤ (s - u) ^ 4 := pow4_nonneg (s - u)
  exact ⟨hid, by omega⟩

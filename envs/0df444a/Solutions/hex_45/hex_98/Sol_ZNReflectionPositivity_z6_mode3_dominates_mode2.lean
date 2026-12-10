-- Prove2me | solution 1 for ZNReflectionPositivity.z6_mode3_dominates_mode2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:24:46.754709+00:00
-- url     : https://prove2.me/submissions/eced0e22-0b86-4577-b1d0-faa97ed09eba

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH
import Theorems.hex_b9.hex_09.Thm_ZNReflectionPositivity_int_sq_nonneg

open ZNReflectionPositivity

theorem solution (u : Int) :
    2 * (u ^ 4 + 1) - (u ^ 2 + 1) ^ 2 = (u ^ 2 - 1) ^ 2 ∧ 0 ≤ (u ^ 2 - 1) ^ 2 := by
  constructor
  · grind
  · have hsq : (u ^ 2 - 1) ^ 2 = (u ^ 2 - 1) * (u ^ 2 - 1) := by grind
    rw [hsq]
    exact int_sq_nonneg (u ^ 2 - 1)

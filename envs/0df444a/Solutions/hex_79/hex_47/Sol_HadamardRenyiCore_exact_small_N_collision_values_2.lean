-- Prove2me | solution 2 for HadamardRenyiCore.exact_small_N_collision_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:27:08.611594+00:00
-- url     : https://prove2.me/submissions/98526108-dad4-4846-ab1c-ad82c62ea193

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (c : Int) :
    9 - c * c ≤ 9 ∧
    (2 * 2 + 3 * 2 + 4 : Int) * 12 = 7 * (4 * 2 * (2 + 1)) ∧
    (3 * 3 + 3 * 3 + 4 : Int) * 24 = 11 * (4 * 3 * (3 + 1)) ∧
    (4 * 4 + 3 * 4 + 4 : Int) * 5 = 2 * (4 * 4 * (4 + 1)) := by
  refine ⟨by nlinarith [mul_self_nonneg c], by norm_num, by norm_num, by norm_num⟩

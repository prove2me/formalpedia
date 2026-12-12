-- Prove2me | solution 3 for HadamardRenyiCore.exact_small_N_collision_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:03:53.441251+00:00
-- url     : https://prove2.me/submissions/d4dbba3f-55b3-4c17-ada0-f9b0914c5c06

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_73.hex_10.Thm_HadamardRenyiCore_sq_nonneg

open HadamardRenyiCore

theorem solution (c : Int) :
    9 - c * c ≤ 9 ∧
    (2 * 2 + 3 * 2 + 4 : Int) * 12 = 7 * (4 * 2 * (2 + 1)) ∧
    (3 * 3 + 3 * 3 + 4 : Int) * 24 = 11 * (4 * 3 * (3 + 1)) ∧
    (4 * 4 + 3 * 4 + 4 : Int) * 5 = 2 * (4 * 4 * (4 + 1)) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h : 0 ≤ c * c := sq_nonneg c
  omega

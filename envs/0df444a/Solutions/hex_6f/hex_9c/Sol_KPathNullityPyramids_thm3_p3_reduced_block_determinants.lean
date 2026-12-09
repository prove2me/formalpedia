-- Prove2me | solution 1 for KPathNullityPyramids.thm3_p3_reduced_block_determinants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:11:50.724384+00:00
-- url     : https://prove2.me/submissions/91f65be5-9418-44bd-ac6b-8573a605ba62

import Definitions.hex_7c.hex_46.Def_KPathNullityPyramidsCore_82W8A1

open KPathNullityPyramids

theorem solution (t : Int) :
    ((2 * t + 3) * 4 - (-7) * (-1) = 8 * t + 5) ∧
    ((2 * t + 1) * 3 - 1 * (-1) = 6 * t + 4) ∧
    ((2 * t + 1) * 2 - 1 * (-1) = 4 * t + 3) ∧
    ((2 * t + 2) * 2 - 1 * (-1) = 4 * t + 5) ∧
    ((2 * t + 3) * 3 - (-1) * (-1) = 6 * t + 8) ∧
    ((2 * t + 3) * 4 - (-1) * (-1) = 8 * t + 11) ∧
    ((2 * t + 3) * (2 * 2) - 1 * (1 * 2) + 1 * (0 - (-1) * 2) = 8 * t + 12) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

-- Prove2me | solution 2 for ExteriorOperatorJensen.q3_derangement_equality_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:08:47.077758+00:00
-- url     : https://prove2.me/submissions/dc1ab138-e716-4b0b-839e-39127822962e

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    (-2 : Int) + 1 + 1 = 0 ∧
    2 * ((-2) * (-2) + 1 * 1 + 1 * 1) + 2 * ((-2) * (-2) * (-2) + 1 * 1 * 1 + 1 * 1 * 1) = 0 := by
  decide

-- Prove2me | solution 1 for ExteriorOperatorJensen.schur_complement_block_2x2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:04:52.568022+00:00
-- url     : https://prove2.me/submissions/1fa0ba55-392e-4ee1-9987-69266b1fc784

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (b : Int) :
    1 * 1 - b * b = 1 - b * b := by
  rw [Int.mul_one]

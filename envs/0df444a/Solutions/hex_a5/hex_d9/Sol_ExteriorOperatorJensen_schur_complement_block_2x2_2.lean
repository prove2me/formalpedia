-- Prove2me | solution 2 for ExteriorOperatorJensen.schur_complement_block_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:11:35.728626+00:00
-- url     : https://prove2.me/submissions/f9973ecb-715d-4066-9e2c-51507d7c6d76

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (b : Int) :
    1 * 1 - b * b = 1 - b * b := rfl

-- Prove2me | solution 2 for DiamondRigidity.t3_antidiag_extremal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:47:10.27783+00:00
-- url     : https://prove2.me/submissions/49bffa46-0623-4d45-ab2f-71d3151a27c4

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 3 T3 = true := rfl

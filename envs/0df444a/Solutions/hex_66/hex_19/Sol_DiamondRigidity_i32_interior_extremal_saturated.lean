-- Prove2me | solution 1 for DiamondRigidity.i32_interior_extremal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:44:11.061925+00:00
-- url     : https://prove2.me/submissions/be698a15-4e30-4109-a69c-eb927fa83f83

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 2 I32 = true := by decide

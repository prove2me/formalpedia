-- Prove2me | solution 1 for DiamondRigidity.y32_rooted_nonstar_saturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:44:31.298326+00:00
-- url     : https://prove2.me/submissions/c10b6192-bd60-4a67-a8c4-7a61ba790193

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 2 Y32 = true := by decide

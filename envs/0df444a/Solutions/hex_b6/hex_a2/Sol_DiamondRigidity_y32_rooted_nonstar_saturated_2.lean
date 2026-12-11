-- Prove2me | solution 2 for DiamondRigidity.y32_rooted_nonstar_saturated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:46:36.357893+00:00
-- url     : https://prove2.me/submissions/1600578d-57ab-4f68-9601-58d76aaac45a

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 2 Y32 = true := rfl

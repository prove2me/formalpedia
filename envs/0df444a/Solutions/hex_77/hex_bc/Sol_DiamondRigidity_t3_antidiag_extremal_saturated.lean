-- Prove2me | solution 1 for DiamondRigidity.t3_antidiag_extremal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:43:23.600922+00:00
-- url     : https://prove2.me/submissions/a144bcbe-607f-4d46-a8ec-8c97ad2bd9fe

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 3 T3 = true := by decide

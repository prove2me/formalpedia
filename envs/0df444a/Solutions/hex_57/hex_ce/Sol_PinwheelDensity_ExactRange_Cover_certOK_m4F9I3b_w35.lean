-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:19.630573+00:00
-- url     : https://prove2.me/submissions/60b6a1b1-81a6-4cc9-93fc-efaa62aa0fc1

import Definitions.hex_b6.hex_23.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW35 = true := by decide +kernel

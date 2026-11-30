-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w76
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.414762+00:00
-- url     : https://prove2.me/submissions/dcd90ad3-efbc-40ed-a27a-74430eba06a5

import Definitions.hex_1c.hex_5d.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w76

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W76 = true := by decide +kernel

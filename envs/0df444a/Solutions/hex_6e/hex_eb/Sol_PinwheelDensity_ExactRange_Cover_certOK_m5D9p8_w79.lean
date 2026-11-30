-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w79
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.906394+00:00
-- url     : https://prove2.me/submissions/047aa7d9-184b-4fc0-929c-36bc98ace063

import Definitions.hex_30.hex_71.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w79

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W79 = true := by decide +kernel

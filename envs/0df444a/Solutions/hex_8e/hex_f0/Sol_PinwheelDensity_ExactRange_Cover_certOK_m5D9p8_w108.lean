-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w108
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.009002+00:00
-- url     : https://prove2.me/submissions/7d0adac0-e462-40c6-9287-779f905d0446

import Definitions.hex_76.hex_16.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w108

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W108 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w153
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:33.912484+00:00
-- url     : https://prove2.me/submissions/1bd53d48-f874-40d3-92c1-ff43430b1a58

import Definitions.hex_0a.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w153

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W153 = true := by decide +kernel

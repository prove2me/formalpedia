-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w135
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.414172+00:00
-- url     : https://prove2.me/submissions/7de1352d-c821-4de6-9540-eaf3f1d68f0a

import Definitions.hex_42.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w135

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W135 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.106195+00:00
-- url     : https://prove2.me/submissions/4ecd4479-bd39-427b-ad1f-26e0364af29d

import Definitions.hex_00.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W29 = true := by decide +kernel

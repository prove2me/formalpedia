-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.212988+00:00
-- url     : https://prove2.me/submissions/85e97d9f-6a4c-48f0-824f-ec2d558a3680

import Definitions.hex_16.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W37 = true := by decide +kernel

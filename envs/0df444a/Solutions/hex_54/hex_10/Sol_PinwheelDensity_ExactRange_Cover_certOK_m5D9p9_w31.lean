-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:10:52.194479+00:00
-- url     : https://prove2.me/submissions/69bb08a0-f1b9-4429-a458-83eea4eb45a6

import Definitions.hex_27.hex_53.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W31 = true := by decide +kernel

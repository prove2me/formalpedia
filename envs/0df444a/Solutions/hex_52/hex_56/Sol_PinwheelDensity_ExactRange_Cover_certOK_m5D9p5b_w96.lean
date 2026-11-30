-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w96
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.389857+00:00
-- url     : https://prove2.me/submissions/4e65fdc7-8651-4fd8-9d51-b86161e4a74c

import Definitions.hex_f7.hex_f8.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w96

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW96 = true := by decide +kernel

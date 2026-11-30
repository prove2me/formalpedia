-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w116
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.860571+00:00
-- url     : https://prove2.me/submissions/19cb170d-c66c-4bde-b067-a6740f8ba64e

import Definitions.hex_4f.hex_d6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w116

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW116 = true := by decide +kernel

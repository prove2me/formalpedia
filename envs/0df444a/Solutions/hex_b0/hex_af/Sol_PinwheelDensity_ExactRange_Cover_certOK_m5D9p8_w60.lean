-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:38.994039+00:00
-- url     : https://prove2.me/submissions/2c4ec424-4ced-48ee-82f8-f3a5592dfb9d

import Definitions.hex_76.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W60 = true := by decide +kernel

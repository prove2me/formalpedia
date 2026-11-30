-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w118
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.595203+00:00
-- url     : https://prove2.me/submissions/33c4164c-5980-4863-96df-77c57174d9bb

import Definitions.hex_d9.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w118

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W118 = true := by decide +kernel

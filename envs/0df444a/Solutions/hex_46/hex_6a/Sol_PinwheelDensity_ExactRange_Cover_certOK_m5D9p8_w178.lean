-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w178
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:01.761835+00:00
-- url     : https://prove2.me/submissions/d6481831-cff3-4e0d-9dcb-9669433fa419

import Definitions.hex_ac.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w178

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W178 = true := by decide +kernel

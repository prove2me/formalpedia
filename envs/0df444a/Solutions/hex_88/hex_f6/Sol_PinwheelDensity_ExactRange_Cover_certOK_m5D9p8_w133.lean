-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w133
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:38.902933+00:00
-- url     : https://prove2.me/submissions/05ae2698-6a9a-48a6-826d-2d0c9342708e

import Definitions.hex_1b.hex_af.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w133

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W133 = true := by decide +kernel

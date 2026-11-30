-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w116
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:28.137139+00:00
-- url     : https://prove2.me/submissions/270cb94d-b054-4585-a932-42397302e3c0

import Definitions.hex_a8.hex_fb.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w116

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W116 = true := by decide +kernel

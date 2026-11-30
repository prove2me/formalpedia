-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:34.19114+00:00
-- url     : https://prove2.me/submissions/b078002d-0b6a-427f-a4d3-f14ce5e210b3

import Definitions.hex_75.hex_48.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W55 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w57
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:24.659258+00:00
-- url     : https://prove2.me/submissions/ba36804b-d9b8-4ff9-9329-6830a595c5da

import Definitions.hex_31.hex_1b.Def_PinwheelDensity_ExactRange_Cert_m5D8_w57

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W57 = true := by decide +kernel

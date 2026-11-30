-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w80
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:44.82925+00:00
-- url     : https://prove2.me/submissions/83c8106f-b252-4396-9799-fb764e8227ed

import Definitions.hex_bf.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w80

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W80 = true := by decide +kernel

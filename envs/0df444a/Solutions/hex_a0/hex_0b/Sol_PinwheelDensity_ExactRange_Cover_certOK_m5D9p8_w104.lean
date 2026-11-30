-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w104
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.016167+00:00
-- url     : https://prove2.me/submissions/dce77b6b-0344-4715-b980-d0eb38963bb9

import Definitions.hex_d5.hex_05.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w104

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W104 = true := by decide +kernel

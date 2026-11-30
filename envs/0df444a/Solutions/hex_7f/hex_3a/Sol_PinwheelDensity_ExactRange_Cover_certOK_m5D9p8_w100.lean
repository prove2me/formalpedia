-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w100
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.330652+00:00
-- url     : https://prove2.me/submissions/32d58384-4728-4a66-92d3-0e88b6218550

import Definitions.hex_a1.hex_49.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w100

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W100 = true := by decide +kernel

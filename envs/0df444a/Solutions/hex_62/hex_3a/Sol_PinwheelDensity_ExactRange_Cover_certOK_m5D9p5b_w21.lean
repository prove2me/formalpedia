-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:53.576702+00:00
-- url     : https://prove2.me/submissions/bfde0d6f-1039-4128-9dd9-dc7b91c37b8d

import Definitions.hex_84.hex_81.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW21 = true := by decide +kernel

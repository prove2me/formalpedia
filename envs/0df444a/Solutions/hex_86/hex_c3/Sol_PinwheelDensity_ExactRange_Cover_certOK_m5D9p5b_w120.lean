-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w120
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:58:33.373531+00:00
-- url     : https://prove2.me/submissions/0327eee6-ae56-42ef-b392-4b4b54dc3e45

import Definitions.hex_77.hex_68.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w120

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW120 = true := by decide +kernel

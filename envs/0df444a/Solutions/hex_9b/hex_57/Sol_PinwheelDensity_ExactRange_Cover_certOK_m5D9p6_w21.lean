-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:06.186151+00:00
-- url     : https://prove2.me/submissions/46fa6e36-e281-4a3e-899e-a48f92872416

import Definitions.hex_83.hex_bf.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W21 = true := by decide +kernel

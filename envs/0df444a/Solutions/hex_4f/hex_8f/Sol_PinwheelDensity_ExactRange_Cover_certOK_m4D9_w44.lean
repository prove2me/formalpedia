-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:05:14.707388+00:00
-- url     : https://prove2.me/submissions/dabe24e0-846c-4018-9923-d7979b0364c4

import Definitions.hex_97.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4D9_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W44 = true := by decide +kernel

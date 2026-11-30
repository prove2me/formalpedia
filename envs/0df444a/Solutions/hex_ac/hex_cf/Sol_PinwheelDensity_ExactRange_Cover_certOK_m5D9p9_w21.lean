-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:58.344861+00:00
-- url     : https://prove2.me/submissions/9b86c136-e610-4798-ba3d-a3a8187204f1

import Definitions.hex_b2.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W21 = true := by decide +kernel

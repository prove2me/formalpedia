-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w75
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.341129+00:00
-- url     : https://prove2.me/submissions/525ca8ab-360c-48fc-9fc2-3d8df2498b0c

import Definitions.hex_bf.hex_70.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w75

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W75 = true := by decide +kernel

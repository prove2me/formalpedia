-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:02:04.875131+00:00
-- url     : https://prove2.me/submissions/fff6e524-5f6f-49fd-bfd2-5e149ecd4014

import Definitions.hex_7f.hex_b3.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W6 = true := by decide +kernel

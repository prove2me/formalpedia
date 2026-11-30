-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w176
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:15.018924+00:00
-- url     : https://prove2.me/submissions/0b0f3905-7be2-4009-ac8e-44acf5911569

import Definitions.hex_5c.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w176

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W176 = true := by decide +kernel

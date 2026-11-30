-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.257383+00:00
-- url     : https://prove2.me/submissions/23d4d3ef-0fcf-4f1c-a848-c4223e97455a

import Definitions.hex_5b.hex_db.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W22 = true := by decide +kernel

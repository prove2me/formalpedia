-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w81
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:14:43.144922+00:00
-- url     : https://prove2.me/submissions/3102fb74-83ef-4832-b1c2-5747cacc1819

import Definitions.hex_6a.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w81

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W81 = true := by decide +kernel

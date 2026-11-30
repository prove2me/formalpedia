-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w78
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:10.572661+00:00
-- url     : https://prove2.me/submissions/67b54c12-b4c9-4a9e-99ab-88f86f285cdf

import Definitions.hex_d7.hex_7f.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w78

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W78 = true := by decide +kernel

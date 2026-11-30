-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w152
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:14.452206+00:00
-- url     : https://prove2.me/submissions/82caee12-984c-4246-bfcf-74222556fb66

import Definitions.hex_b0.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w152

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W152 = true := by decide +kernel

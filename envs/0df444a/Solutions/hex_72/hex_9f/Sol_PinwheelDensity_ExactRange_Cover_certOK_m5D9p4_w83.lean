-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w83
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:17.660182+00:00
-- url     : https://prove2.me/submissions/58cfe48e-e7a7-4b47-8cb6-81e8a616f903

import Definitions.hex_a5.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w83

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W83 = true := by decide +kernel

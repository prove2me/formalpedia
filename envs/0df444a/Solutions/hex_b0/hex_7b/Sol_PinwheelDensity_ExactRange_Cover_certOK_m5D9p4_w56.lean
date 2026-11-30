-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:35.707178+00:00
-- url     : https://prove2.me/submissions/7f156118-e443-4989-b7f3-f48959e9685d

import Definitions.hex_45.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W56 = true := by decide +kernel

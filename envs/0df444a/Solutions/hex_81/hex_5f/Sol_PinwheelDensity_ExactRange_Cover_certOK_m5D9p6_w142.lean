-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w142
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.71895+00:00
-- url     : https://prove2.me/submissions/03cf16d9-4f61-4d63-a71d-1fd74b221fe8

import Definitions.hex_89.hex_16.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w142

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W142 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:21.98355+00:00
-- url     : https://prove2.me/submissions/959bc5d5-19f4-4ed8-84f5-d5d7079a5496

import Definitions.hex_d1.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W34 = true := by decide +kernel

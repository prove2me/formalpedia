-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w71
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:10.506728+00:00
-- url     : https://prove2.me/submissions/90bb6862-10e2-4787-a1a4-d19b402c347c

import Definitions.hex_69.hex_16.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w71

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W71 = true := by decide +kernel

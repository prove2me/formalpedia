-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:53.781531+00:00
-- url     : https://prove2.me/submissions/09beb799-c344-455d-8820-a6aa128f2eb1

import Definitions.hex_61.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W36 = true := by decide +kernel

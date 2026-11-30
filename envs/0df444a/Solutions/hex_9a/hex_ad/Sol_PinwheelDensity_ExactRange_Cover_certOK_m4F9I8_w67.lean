-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w67
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:10:46.661009+00:00
-- url     : https://prove2.me/submissions/162c3b8f-b02b-4370-8583-c18c420203ce

import Definitions.hex_10.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w67

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W67 = true := by decide +kernel

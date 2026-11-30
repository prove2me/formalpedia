-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.864829+00:00
-- url     : https://prove2.me/submissions/39dba784-af88-420a-8171-f98167a63c8d

import Definitions.hex_35.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W55 = true := by decide +kernel

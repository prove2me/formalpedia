-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:12:01.625746+00:00
-- url     : https://prove2.me/submissions/d71d5dd3-d1b9-4ef9-be4d-a96844b8d85c

import Definitions.hex_e8.hex_84.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W14 = true := by decide +kernel

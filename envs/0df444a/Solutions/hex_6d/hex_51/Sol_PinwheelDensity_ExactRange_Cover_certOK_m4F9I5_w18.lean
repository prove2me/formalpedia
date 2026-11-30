-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:27.771623+00:00
-- url     : https://prove2.me/submissions/a290fef4-586d-436f-998b-f7c0184f7445

import Definitions.hex_a8.hex_12.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W18 = true := by decide +kernel

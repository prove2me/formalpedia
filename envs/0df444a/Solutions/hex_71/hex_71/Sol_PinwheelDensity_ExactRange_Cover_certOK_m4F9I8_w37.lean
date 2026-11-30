-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:19:55.40032+00:00
-- url     : https://prove2.me/submissions/b80b6a2b-272a-419a-927b-4c59304ecc32

import Definitions.hex_2b.hex_30.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W37 = true := by decide +kernel

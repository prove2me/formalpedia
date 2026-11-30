-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:13.170239+00:00
-- url     : https://prove2.me/submissions/c308a148-99fe-41c0-a01f-21ec169f6b2b

import Definitions.hex_91.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W34 = true := by decide +kernel

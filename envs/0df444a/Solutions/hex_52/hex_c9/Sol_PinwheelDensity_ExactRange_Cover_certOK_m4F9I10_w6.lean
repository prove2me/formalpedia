-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:42.057769+00:00
-- url     : https://prove2.me/submissions/d5b2fe0f-eddb-4f76-965c-0fec36deefe9

import Definitions.hex_0a.hex_e7.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W6 = true := by decide +kernel

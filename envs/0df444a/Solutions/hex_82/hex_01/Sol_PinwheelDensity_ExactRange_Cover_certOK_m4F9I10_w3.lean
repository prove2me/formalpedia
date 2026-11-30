-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:23.57715+00:00
-- url     : https://prove2.me/submissions/138dfa91-def9-410c-9d13-2d6d7d57ed0f

import Definitions.hex_be.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W3 = true := by decide +kernel

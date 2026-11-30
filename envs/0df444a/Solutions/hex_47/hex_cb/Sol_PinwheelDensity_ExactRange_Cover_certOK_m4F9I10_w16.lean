-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:53.749766+00:00
-- url     : https://prove2.me/submissions/a3c515bb-c718-4e5b-b107-8978bdfdcba7

import Definitions.hex_da.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W16 = true := by decide +kernel

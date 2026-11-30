-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.646725+00:00
-- url     : https://prove2.me/submissions/84e652d4-eb72-4b71-b454-c303dfe018e0

import Definitions.hex_2e.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W7 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.691081+00:00
-- url     : https://prove2.me/submissions/63abdac3-d998-4a1a-9129-00d6b026ffae

import Definitions.hex_54.hex_56.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W28 = true := by decide +kernel

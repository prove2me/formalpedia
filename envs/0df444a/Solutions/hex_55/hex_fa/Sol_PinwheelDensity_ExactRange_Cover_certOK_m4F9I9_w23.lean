-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:34:54.564534+00:00
-- url     : https://prove2.me/submissions/ccd15bc1-57ec-4673-818d-4a917aa47976

import Definitions.hex_4d.hex_88.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W23 = true := by decide +kernel

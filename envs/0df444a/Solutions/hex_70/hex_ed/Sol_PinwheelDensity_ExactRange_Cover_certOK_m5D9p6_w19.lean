-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:19.872334+00:00
-- url     : https://prove2.me/submissions/d46ac7c3-ede2-4705-9849-748fef01ce42

import Definitions.hex_88.hex_0a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W19 = true := by decide +kernel

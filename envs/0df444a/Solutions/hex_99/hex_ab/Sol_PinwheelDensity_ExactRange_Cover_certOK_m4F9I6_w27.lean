-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:44.353638+00:00
-- url     : https://prove2.me/submissions/4e014b50-9fef-41a4-8aa2-039325dbb514

import Definitions.hex_8e.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W27 = true := by decide +kernel

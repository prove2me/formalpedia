-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.860292+00:00
-- url     : https://prove2.me/submissions/c9c4de1e-6df2-4226-be5b-f7ccc4d50ea6

import Definitions.hex_7a.hex_11.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W41 = true := by decide +kernel

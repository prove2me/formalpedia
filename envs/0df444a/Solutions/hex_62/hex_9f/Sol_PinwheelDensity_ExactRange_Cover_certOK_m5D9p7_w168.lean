-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w168
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:13.223724+00:00
-- url     : https://prove2.me/submissions/6d12e0ac-b972-429d-848c-81432b03cb6e

import Definitions.hex_c6.hex_fb.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w168

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W168 = true := by decide +kernel

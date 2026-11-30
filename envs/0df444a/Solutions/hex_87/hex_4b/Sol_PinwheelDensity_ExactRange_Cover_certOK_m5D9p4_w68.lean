-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w68
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:20.939539+00:00
-- url     : https://prove2.me/submissions/fda568d2-0ea3-4e77-8287-70c73a1a2d66

import Definitions.hex_7e.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w68

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W68 = true := by decide +kernel

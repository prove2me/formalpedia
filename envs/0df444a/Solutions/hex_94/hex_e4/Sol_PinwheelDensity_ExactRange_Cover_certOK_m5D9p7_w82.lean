-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w82
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:56.600139+00:00
-- url     : https://prove2.me/submissions/dd17eea6-05fd-4bbb-925a-7043d9410551

import Definitions.hex_8f.hex_0c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w82

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W82 = true := by decide +kernel

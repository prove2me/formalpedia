-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:25.038135+00:00
-- url     : https://prove2.me/submissions/3e807560-e60b-4d34-902f-85ed9551b71a

import Definitions.hex_af.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W43 = true := by decide +kernel

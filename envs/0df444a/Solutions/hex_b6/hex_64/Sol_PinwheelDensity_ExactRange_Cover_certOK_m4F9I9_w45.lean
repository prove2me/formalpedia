-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:17.310641+00:00
-- url     : https://prove2.me/submissions/b9d5625d-64de-453c-a331-28bc73daa424

import Definitions.hex_d1.hex_17.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W45 = true := by decide +kernel

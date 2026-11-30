-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:47:51.439896+00:00
-- url     : https://prove2.me/submissions/22ef9aa7-44c8-4172-80c1-6e993aebf4a5

import Definitions.hex_26.hex_82.Def_PinwheelDensity_ExactRange_Cert_m5D8_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W45 = true := by decide +kernel

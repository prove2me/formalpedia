-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w183
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.644206+00:00
-- url     : https://prove2.me/submissions/90da7b71-589d-44e7-910a-41407014e17a

import Definitions.hex_b7.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w183

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W183 = true := by decide +kernel

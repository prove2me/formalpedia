-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w73
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:38.608134+00:00
-- url     : https://prove2.me/submissions/9386817b-3de8-4033-986d-f0731018f268

import Definitions.hex_7b.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w73

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W73 = true := by decide +kernel

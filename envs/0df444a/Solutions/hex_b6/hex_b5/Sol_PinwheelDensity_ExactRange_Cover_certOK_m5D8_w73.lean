-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w73
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:17:27.300275+00:00
-- url     : https://prove2.me/submissions/8793245c-22b1-4133-9e81-4a03acb4f5f9

import Definitions.hex_13.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m5D8_w73

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W73 = true := by decide +kernel

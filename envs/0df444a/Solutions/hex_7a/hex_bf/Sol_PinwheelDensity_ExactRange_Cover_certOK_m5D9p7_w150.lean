-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w150
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.427279+00:00
-- url     : https://prove2.me/submissions/97664623-1243-4a98-85be-da9d21f94e8f

import Definitions.hex_cf.hex_13.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w150

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W150 = true := by decide +kernel

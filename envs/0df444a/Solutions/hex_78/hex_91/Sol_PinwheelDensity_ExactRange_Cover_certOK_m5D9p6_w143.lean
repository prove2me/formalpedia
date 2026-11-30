-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w143
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.234355+00:00
-- url     : https://prove2.me/submissions/2705e3a0-5d27-4838-9c25-6d229f198366

import Definitions.hex_4d.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w143

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W143 = true := by decide +kernel

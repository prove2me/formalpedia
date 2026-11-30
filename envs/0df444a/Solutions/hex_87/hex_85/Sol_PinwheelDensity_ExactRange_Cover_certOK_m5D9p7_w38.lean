-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:52.369307+00:00
-- url     : https://prove2.me/submissions/77e26773-6393-468a-a052-d7fb36eef027

import Definitions.hex_ca.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W38 = true := by decide +kernel

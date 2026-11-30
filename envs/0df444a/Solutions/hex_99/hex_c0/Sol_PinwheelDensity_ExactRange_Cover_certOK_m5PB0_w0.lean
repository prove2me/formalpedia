-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5PB0_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:58.977241+00:00
-- url     : https://prove2.me/submissions/e67d748d-6b68-4332-afce-fdcdd1897efe

import Definitions.hex_18.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m5PB0_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5PB0W0 = true := by decide +kernel

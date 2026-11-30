-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:16:30.179474+00:00
-- url     : https://prove2.me/submissions/86644195-3c27-49f2-9600-786fc3e9ac66

import Definitions.hex_43.hex_ee.Def_PinwheelDensity_ExactRange_Cert_m4D9_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W43 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:38:48.43649+00:00
-- url     : https://prove2.me/submissions/a110cc33-da61-49c0-99cc-ff41524aac66

import Definitions.hex_8d.hex_c9.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W46 = true := by decide +kernel

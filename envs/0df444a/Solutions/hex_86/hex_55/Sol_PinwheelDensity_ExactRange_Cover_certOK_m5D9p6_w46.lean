-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:35.650957+00:00
-- url     : https://prove2.me/submissions/e4eed69f-d919-438f-a69e-5ca7c2f5fd30

import Definitions.hex_8f.hex_b9.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W46 = true := by decide +kernel

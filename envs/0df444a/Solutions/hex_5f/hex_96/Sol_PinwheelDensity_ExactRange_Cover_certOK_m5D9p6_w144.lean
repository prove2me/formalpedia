-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w144
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:49.803053+00:00
-- url     : https://prove2.me/submissions/78920b28-352e-4d70-9547-053bf289bfbb

import Definitions.hex_fa.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w144

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W144 = true := by decide +kernel

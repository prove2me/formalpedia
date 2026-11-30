-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.601324+00:00
-- url     : https://prove2.me/submissions/fd0986b0-e2ff-46dd-91a0-8d03c5a24f56

import Definitions.hex_56.hex_5b.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W39 = true := by decide +kernel

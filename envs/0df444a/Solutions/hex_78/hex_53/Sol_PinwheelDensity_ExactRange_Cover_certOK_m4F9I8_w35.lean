-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.787149+00:00
-- url     : https://prove2.me/submissions/96193582-5bac-4899-b534-39ae9a42c217

import Definitions.hex_4f.hex_69.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W35 = true := by decide +kernel

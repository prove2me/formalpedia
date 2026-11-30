-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:56.424151+00:00
-- url     : https://prove2.me/submissions/14777428-1a4d-4e64-8685-406b60637a41

import Definitions.hex_83.hex_58.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W17 = true := by decide +kernel

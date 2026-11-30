-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:19:31.474263+00:00
-- url     : https://prove2.me/submissions/4cc6aa85-0d47-4885-af8f-df454a101a97

import Definitions.hex_83.hex_32.Def_PinwheelDensity_ExactRange_Cert_m4D9_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W11 = true := by decide +kernel

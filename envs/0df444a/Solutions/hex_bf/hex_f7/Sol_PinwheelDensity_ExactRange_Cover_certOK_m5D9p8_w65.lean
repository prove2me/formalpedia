-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w65
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.078044+00:00
-- url     : https://prove2.me/submissions/38b02187-643b-4499-acea-5ed2b112a380

import Definitions.hex_0c.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w65

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W65 = true := by decide +kernel

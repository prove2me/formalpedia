-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.266509+00:00
-- url     : https://prove2.me/submissions/4746ca92-7e87-44f8-950f-7b036a78b8d7

import Definitions.hex_08.hex_c1.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W43 = true := by decide +kernel

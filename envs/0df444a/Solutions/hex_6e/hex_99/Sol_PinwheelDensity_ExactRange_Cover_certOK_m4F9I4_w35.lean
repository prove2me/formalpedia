-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.538113+00:00
-- url     : https://prove2.me/submissions/77bb5025-93b0-4ed1-a6aa-124647c31c04

import Definitions.hex_24.hex_75.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W35 = true := by decide +kernel

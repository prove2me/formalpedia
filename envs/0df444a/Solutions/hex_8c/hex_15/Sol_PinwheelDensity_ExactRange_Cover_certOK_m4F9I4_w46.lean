-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:26.184847+00:00
-- url     : https://prove2.me/submissions/699de845-5dbb-4738-b74c-6520c703ec3b

import Definitions.hex_87.hex_96.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W46 = true := by decide +kernel

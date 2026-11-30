-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.322253+00:00
-- url     : https://prove2.me/submissions/795d7955-9b98-4074-94f8-46d5fab7e82b

import Definitions.hex_e7.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W61 = true := by decide +kernel

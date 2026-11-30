-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.651537+00:00
-- url     : https://prove2.me/submissions/f845f226-7870-4278-b8a4-dba7f0a173da

import Definitions.hex_00.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W31 = true := by decide +kernel

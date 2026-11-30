-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w69
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.696389+00:00
-- url     : https://prove2.me/submissions/aa0b91fc-2b73-4f99-9a68-90a90af639fd

import Definitions.hex_50.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w69

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W69 = true := by decide +kernel

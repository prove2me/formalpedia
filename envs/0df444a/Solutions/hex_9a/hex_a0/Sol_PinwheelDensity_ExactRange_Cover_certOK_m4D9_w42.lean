-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:14.948267+00:00
-- url     : https://prove2.me/submissions/268fdb3a-2275-4a4a-a279-6e365ed89b5d

import Definitions.hex_da.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m4D9_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W42 = true := by decide +kernel

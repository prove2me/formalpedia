-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:06:53.021867+00:00
-- url     : https://prove2.me/submissions/bde9be72-9b1b-4b3b-bf81-73bb942adf5c

import Definitions.hex_aa.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W31 = true := by decide +kernel

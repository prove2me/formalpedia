-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.850704+00:00
-- url     : https://prove2.me/submissions/bbaa00ec-76e3-472a-aa79-104d7879b6bc

import Definitions.hex_2d.hex_27.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W46 = true := by decide +kernel

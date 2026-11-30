-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.333566+00:00
-- url     : https://prove2.me/submissions/a8e7869b-7c75-4e7c-8935-6e2a1aa52df5

import Definitions.hex_5b.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W51 = true := by decide +kernel

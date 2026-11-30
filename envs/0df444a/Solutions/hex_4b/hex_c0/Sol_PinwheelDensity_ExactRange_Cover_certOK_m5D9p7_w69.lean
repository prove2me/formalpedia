-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w69
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.375934+00:00
-- url     : https://prove2.me/submissions/5f27aca0-3068-4b68-bbcb-4efd57d92c11

import Definitions.hex_b4.hex_35.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w69

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W69 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.732787+00:00
-- url     : https://prove2.me/submissions/285fbb7c-c633-4609-b2f1-b3866a243844

import Definitions.hex_b3.hex_f1.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W53 = true := by decide +kernel

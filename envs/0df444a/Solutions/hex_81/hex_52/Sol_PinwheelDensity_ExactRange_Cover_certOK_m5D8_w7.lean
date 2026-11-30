-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:46:06.998232+00:00
-- url     : https://prove2.me/submissions/86dba85f-6011-48f7-8857-23c3364384bc

import Definitions.hex_e2.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m5D8_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W7 = true := by decide +kernel

-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:09:05.709745+00:00
-- url     : https://prove2.me/submissions/460504f8-6d79-4aa6-bd0b-a01387799d29

import Definitions.hex_14.hex_80.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W47 = true := by decide +kernel

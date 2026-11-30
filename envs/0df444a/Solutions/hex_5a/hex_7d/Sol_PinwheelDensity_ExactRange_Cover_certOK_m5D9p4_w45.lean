-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:23:10.21463+00:00
-- url     : https://prove2.me/submissions/ba0df22b-2b8b-4efd-bb0d-2835e9747c29

import Definitions.hex_77.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W45 = true := by decide +kernel

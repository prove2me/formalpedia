-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:14:59.347965+00:00
-- url     : https://prove2.me/submissions/0855b9c9-adf4-423d-8adf-14bf20134ccc

import Definitions.hex_e3.hex_39.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W31 = true := by decide +kernel

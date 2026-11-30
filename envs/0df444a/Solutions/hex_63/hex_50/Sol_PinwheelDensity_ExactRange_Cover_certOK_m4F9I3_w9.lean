-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:08:46.123902+00:00
-- url     : https://prove2.me/submissions/0e828d78-24ac-438e-a75f-02929cb1b78e

import Definitions.hex_6e.hex_21.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3W9 = true := by decide +kernel

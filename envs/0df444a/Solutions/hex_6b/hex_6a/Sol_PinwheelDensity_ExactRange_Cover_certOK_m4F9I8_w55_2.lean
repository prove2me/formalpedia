-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w55
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:51.082806+00:00
-- url     : https://prove2.me/submissions/dee3ddc2-c8dd-4361-b579-19f0f5a4d6a4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_35.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w55
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W55 = true := by
  first | rfl | decide

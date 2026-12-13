-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w86
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:07.493675+00:00
-- url     : https://prove2.me/submissions/96705a1e-6d4b-4626-a318-8550dc897a3d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_29.hex_66.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w86
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W86 = true := by
  first | rfl | decide

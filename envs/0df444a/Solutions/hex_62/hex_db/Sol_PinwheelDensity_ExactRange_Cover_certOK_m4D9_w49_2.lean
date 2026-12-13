-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w49
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:25.245759+00:00
-- url     : https://prove2.me/submissions/b1ee35d3-9e93-43d9-9404-4e7832d0ef85

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_29.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m4D9_w49
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W49 = true := by
  first | rfl | decide

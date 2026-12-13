-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:58.852361+00:00
-- url     : https://prove2.me/submissions/f29a1a16-c7d3-4f2f-8973-4a25514eb61d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6d.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w7
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I7W7 = true := by
  first | rfl | decide

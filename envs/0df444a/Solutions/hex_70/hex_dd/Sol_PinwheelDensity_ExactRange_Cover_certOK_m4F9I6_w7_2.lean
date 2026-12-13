-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:59.052008+00:00
-- url     : https://prove2.me/submissions/96aba38b-53e2-4be9-b0d1-605bee1316d6

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b9.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w7
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I6W7 = true := by
  first | rfl | decide

-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w82
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:54.360614+00:00
-- url     : https://prove2.me/submissions/3e158f61-89af-45d7-9532-833391bb3369

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_be.hex_1b.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w82
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p4W82 = true := by
  first | rfl | decide

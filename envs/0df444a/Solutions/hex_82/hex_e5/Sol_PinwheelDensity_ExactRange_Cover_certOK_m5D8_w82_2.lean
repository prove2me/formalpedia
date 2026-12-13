-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w82
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:17.738656+00:00
-- url     : https://prove2.me/submissions/599b1c8c-c3e5-4353-bc3f-183605764f7b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_6a.hex_d4.Def_PinwheelDensity_ExactRange_Cert_m5D8_w82
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W82 = true := by
  first | rfl | decide

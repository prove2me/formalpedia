-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w40
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:16.494729+00:00
-- url     : https://prove2.me/submissions/c7aa5c2f-82bf-47e3-b405-8f6f69e532d7

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b0.hex_bf.Def_PinwheelDensity_ExactRange_Cert_m5D8_w40
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W40 = true := by
  first | rfl | decide

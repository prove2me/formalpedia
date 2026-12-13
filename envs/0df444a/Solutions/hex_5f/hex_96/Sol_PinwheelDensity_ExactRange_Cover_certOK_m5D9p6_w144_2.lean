-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w144
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:42.338971+00:00
-- url     : https://prove2.me/submissions/0e4b8636-be19-42fd-ba1f-532e9aca5c2d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_fa.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w144
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p6W144 = true := by
  first | rfl | decide

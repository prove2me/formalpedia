-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:11.463475+00:00
-- url     : https://prove2.me/submissions/f3fcacc5-45b1-4aef-adf3-3dbe9e4c6b14

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_42.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w13
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I11W13 = true := by
  first | rfl | decide

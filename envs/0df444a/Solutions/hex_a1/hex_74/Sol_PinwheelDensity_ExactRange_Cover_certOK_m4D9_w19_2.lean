-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:23.961841+00:00
-- url     : https://prove2.me/submissions/37055ab9-8f75-4460-8b71-15bcc58af49a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_84.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m4D9_w19
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W19 = true := by
  first | rfl | decide

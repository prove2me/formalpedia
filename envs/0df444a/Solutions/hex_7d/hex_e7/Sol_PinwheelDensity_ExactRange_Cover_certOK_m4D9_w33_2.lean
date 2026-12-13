-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:22.423482+00:00
-- url     : https://prove2.me/submissions/e6b1bb9a-0d70-46f2-99b2-b4e5c7e2eecf

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ae.hex_80.Def_PinwheelDensity_ExactRange_Cert_m4D9_w33
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W33 = true := by
  first | rfl | decide

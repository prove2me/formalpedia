-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w42
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:23.410986+00:00
-- url     : https://prove2.me/submissions/a545927f-2444-4d72-9362-4f569ce7b984

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_da.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m4D9_w42
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W42 = true := by
  first | rfl | decide

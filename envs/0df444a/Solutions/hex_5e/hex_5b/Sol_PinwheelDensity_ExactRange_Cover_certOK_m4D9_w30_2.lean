-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w30
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:22.854601+00:00
-- url     : https://prove2.me/submissions/8e827f03-b80c-4f89-b73c-c383c9b166c0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2b.hex_6f.Def_PinwheelDensity_ExactRange_Cert_m4D9_w30
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W30 = true := by
  first | rfl | decide

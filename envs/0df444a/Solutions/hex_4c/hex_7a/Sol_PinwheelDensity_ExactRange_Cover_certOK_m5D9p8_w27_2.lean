-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:22.713929+00:00
-- url     : https://prove2.me/submissions/7d9041fd-9a9e-4c7f-8bfd-b79de185469a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e4.hex_27.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w27
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W27 = true := by
  first | rfl | decide

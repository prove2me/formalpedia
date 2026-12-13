-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w120
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:24.468132+00:00
-- url     : https://prove2.me/submissions/47a62474-6813-4081-9210-295b8d4a400d

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_56.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w120
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W120 = true := by
  first | rfl | decide

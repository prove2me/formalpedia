-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w46
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:13:24.022718+00:00
-- url     : https://prove2.me/submissions/7a53aefb-a486-4e13-8e16-5726de171260

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f1.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w46
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W46 = true := by
  first | rfl | decide

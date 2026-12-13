-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:43.416967+00:00
-- url     : https://prove2.me/submissions/4aabf240-cddd-45a2-802f-dde67c48be8e

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_24.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w2
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I2W2 = true := by
  first | rfl | decide

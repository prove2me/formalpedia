-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:37.043055+00:00
-- url     : https://prove2.me/submissions/9e37cfc5-eb87-424c-8cba-839b6110d44a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_31.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w8
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I12W8 = true := by
  first | rfl | decide

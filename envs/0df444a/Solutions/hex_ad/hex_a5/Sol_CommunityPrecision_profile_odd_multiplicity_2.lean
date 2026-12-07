-- Prove2me | solution 2 for CommunityPrecision.profile_odd_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:16.583499+00:00
-- url     : https://prove2.me/submissions/a6f32843-f6a6-4260-9d3b-4099e49e7f3c

import Std
import Definitions.hex_93.hex_9c.Def_CommunityPrecisionProfile
set_option autoImplicit true
open CommunityPrecision
theorem solution : oddMultiplicity profile = 1142904672 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for CommunityPrecision.profile_call_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:54:53.123487+00:00
-- url     : https://prove2.me/submissions/a1ce7d7b-535a-4640-870d-820eb0da83d1

import Std
import Definitions.hex_93.hex_9c.Def_CommunityPrecisionProfile
set_option autoImplicit true
open CommunityPrecision
theorem solution : (profile.map Prod.snd).sum = 2640757392 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

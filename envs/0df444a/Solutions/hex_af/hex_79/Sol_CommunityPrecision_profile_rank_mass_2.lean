-- Prove2me | solution 2 for CommunityPrecision.profile_rank_mass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:18.208591+00:00
-- url     : https://prove2.me/submissions/54b3f5ae-ab5f-435c-907f-da5c2d337135

import Std
import Definitions.hex_93.hex_9c.Def_CommunityPrecisionProfile
set_option autoImplicit true
open CommunityPrecision
theorem solution : rankMass profile = 421548223824 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

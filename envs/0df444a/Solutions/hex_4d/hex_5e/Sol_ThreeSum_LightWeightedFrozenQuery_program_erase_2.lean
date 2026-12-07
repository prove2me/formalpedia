-- Prove2me | solution 2 for ThreeSum.LightWeightedFrozenQuery.program_erase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:16.534485+00:00
-- url     : https://prove2.me/submissions/20677b5a-d2a7-485d-a1aa-b75b6da2cea2

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_44.hex_27.Def_Submission_Weighted_Frozen
set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedFrozenQuery
open Light
theorem solution : program[5]? = some (LightMaskErase.body 5) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for ThreeSum.LightTernaryFrozenQuery.program_erase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:16.15091+00:00
-- url     : https://prove2.me/submissions/9a89f25b-d655-4f95-b7aa-b751f0f71c68

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_80.hex_25.Def_Submission_ThreeSum_LightTernaryFrozenQuery
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFrozenQuery
open Light
theorem solution : program[5]? = some (LightMaskErase.body 5) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

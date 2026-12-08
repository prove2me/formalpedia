-- Prove2me | solution 2 for ThreeSum.LightWeightedFrozenQuery.program_main
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:54.730964+00:00
-- url     : https://prove2.me/submissions/182b1db0-c149-41c5-bf1c-10a64cb5914f

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_44.hex_27.Def_Submission_Weighted_Frozen
set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedFrozenQuery
open Light
theorem solution : program[0]? = some (body 0 1 3 4 5) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

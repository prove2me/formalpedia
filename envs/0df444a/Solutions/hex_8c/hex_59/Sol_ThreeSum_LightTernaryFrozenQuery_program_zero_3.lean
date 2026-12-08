-- Prove2me | solution 3 for ThreeSum.LightTernaryFrozenQuery.program_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:46:28.172291+00:00
-- url     : https://prove2.me/submissions/a9c6cf36-0c56-4b4e-844f-4972d092a180

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_80.hex_25.Def_Submission_ThreeSum_LightTernaryFrozenQuery
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFrozenQuery
open Light
theorem solution : program[4]? = some (LightTernaryCodes.zeroBody 5) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold program; try unfold some; try unfold LightTernaryCodes.zeroBody; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | solution 3 for ThreeSum.LightTernaryFrozenQuery.program_erase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:37.505042+00:00
-- url     : https://prove2.me/submissions/4bd3575e-bc01-4e3d-afb8-394fe725068e

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_80.hex_25.Def_Submission_ThreeSum_LightTernaryFrozenQuery
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFrozenQuery
open Light
theorem solution : program[5]? = some (LightMaskErase.body 5) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold program; try unfold some; try unfold LightMaskErase.body; first | rfl | ring | abel | norm_num | simp_all | grind)

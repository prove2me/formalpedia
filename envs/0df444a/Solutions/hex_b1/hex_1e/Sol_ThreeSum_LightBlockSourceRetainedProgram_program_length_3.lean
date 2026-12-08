-- Prove2me | solution 3 for ThreeSum.LightBlockSourceRetainedProgram.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:41.788989+00:00
-- url     : https://prove2.me/submissions/c0462a17-c09a-45b8-8c99-c058da4529c1

import Definitions.hex_d4.hex_ec.Def_Submission_ThreeSum_LightBlockSourceRetainedHost
import Definitions.hex_b5.hex_32.Def_Submission_ThreeSum_LightBlockSourceRetainedProgram
import Theorems.hex_17.hex_fc.Thm_ThreeSum_LightSourceRetainedStages_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightBlockSourceRetainedProgram
open Light LightPascal LightSubsetAddress LightBlockSourceRetainedHost
open LocalCoverBounds SubsetAddress BlockSourceEncoding LightBlockSourceBuild
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
theorem solution : program.length = 41 := by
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
  | (try unfold program.length; first | rfl | ring | abel | norm_num | simp_all | grind)

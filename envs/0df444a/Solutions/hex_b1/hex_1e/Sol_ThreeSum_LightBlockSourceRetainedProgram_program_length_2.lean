-- Prove2me | solution 2 for ThreeSum.LightBlockSourceRetainedProgram.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.729017+00:00
-- url     : https://prove2.me/submissions/17d60970-2046-4c79-a687-8bc4bb407162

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

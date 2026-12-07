-- Prove2me | solution 2 for ThreeSum.LightBlockSourceCatalogProgram.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.715485+00:00
-- url     : https://prove2.me/submissions/457269ad-821b-4105-8dc4-7a0e7aa38495

import Definitions.hex_42.hex_30.Def_Submission_ThreeSum_LightBlockSourceCatalog
import Definitions.hex_14.hex_70.Def_Submission_ThreeSum_LightBlockSourceBatchProgram
import Definitions.hex_6c.hex_56.Def_Submission_ThreeSum_LightBlockSourceCatalogProgram
import Theorems.hex_92.hex_1d.Thm_ThreeSum_LightBlockSourceBatchProgram_program_length
import Theorems.hex_b1.hex_1e.Thm_ThreeSum_LightBlockSourceRetainedProgram_program_length
import Theorems.hex_1a.hex_69.Thm_ThreeSum_LightSourceOccurrenceArray_program_length
import Theorems.hex_17.hex_fc.Thm_ThreeSum_LightSourceRetainedStages_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightBlockSourceCatalogProgram
open Light SubsetAddress LightBlockSourceCatalog
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem solution : program.length = 47 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

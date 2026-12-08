-- Prove2me | solution 3 for ThreeSum.LightBlockSourceCatalogProgram.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:20.2393+00:00
-- url     : https://prove2.me/submissions/8821ebd0-be0f-4898-9d98-edc019daf97f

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

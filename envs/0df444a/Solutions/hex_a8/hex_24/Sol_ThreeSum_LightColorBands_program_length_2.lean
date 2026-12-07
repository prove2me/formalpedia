-- Prove2me | solution 2 for ThreeSum.LightColorBands.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.349421+00:00
-- url     : https://prove2.me/submissions/e8505e52-1a8e-423a-8203-5add639118c4

import Definitions.hex_0a.hex_bc.Def_Submission_ThreeSum_LightColorClasses
import Definitions.hex_01.hex_78.Def_Submission_ThreeSum_ColorBandBounds
import Definitions.hex_76.hex_b1.Def_Submission_ThreeSum_LightColorBands
import Theorems.hex_c5.hex_9a.Thm_ThreeSum_LightBandPreprocessing_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightColorBands
open Light ColorClassLists
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program} {d : ℕ}
theorem solution : program.length = 27 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

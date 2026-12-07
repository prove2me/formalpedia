-- Prove2me | solution 2 for ThreeSum.LightSourceBucketBuild.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:39.051784+00:00
-- url     : https://prove2.me/submissions/97a26721-9114-416d-a2c7-f4853bb438ab

import Definitions.hex_89.hex_55.Def_Submission_ThreeSum_LightSourceBucketFromHistogram
import Definitions.hex_4d.hex_af.Def_Submission_ThreeSum_LightSourceBucketBuild
set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceBucketBuild
open Light SourceBuckets LightHistogram
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program} {d : ℕ}
theorem solution : program.length = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

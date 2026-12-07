-- Prove2me | solution 2 for ThreeSum.Switch.actual_totalSize
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:09.887745+00:00
-- url     : https://prove2.me/submissions/3f1d832e-2f5d-4826-af4e-33f7c43bfb39

import Definitions.hex_aa.hex_73.Def_Submission_ThreeSum_BandScales
import Mathlib.Data.Finset.Max
import Definitions.hex_e4.hex_a2.Def_Submission_ThreeSum_Switch
set_option autoImplicit false
open ThreeSum ThreeSum.Switch
open Set ThreeSum.Parameters ThreeSum.Scales
set_option maxHeartbeats 0
noncomputable section
theorem solution (n : ℕ) : mu n = blockCount (inputBits n) * muZero n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for ThreeSum.LightWeightedEnumeration.total_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:36.571956+00:00
-- url     : https://prove2.me/submissions/881640f3-2978-4f42-adcd-23579ce76003

import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_4f.hex_c3.Def_Submission_ThreeSum_LightWeightedEnumeration
import Theorems.hex_83.hex_87.Thm_ThreeSum_LightSubsetEnumeration_work_pos

set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedEnumeration
open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress
open LightSubsetEnumeration (time work_pos)
open scoped BigOperators
variable {lim : Limits} {P : Program}
theorem solution (weights : ℕ → ℕ) : total weights 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega

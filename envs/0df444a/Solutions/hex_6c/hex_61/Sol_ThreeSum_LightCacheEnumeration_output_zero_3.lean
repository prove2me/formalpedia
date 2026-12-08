-- Prove2me | solution 3 for ThreeSum.LightCacheEnumeration.output_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:04.904483+00:00
-- url     : https://prove2.me/submissions/1b46708d-5f49-461b-87ef-186db1a1e26a

import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_fd.hex_96.Def_Submission_Weighted_Addresses
import Definitions.hex_03.hex_b8.Def_Submission_Weighted_LightEnumeration
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero


set_option autoImplicit false
open ThreeSum ThreeSum.LightCacheEnumeration
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open Light ThreeSum.WeightedEnumeration ThreeSum.WeightedAddresses
open ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
theorem solution (T pref : ℕ) : output 0 T pref = [pref] := by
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
  | (try unfold output; try unfold pref; first | rfl | simp_all | ring | omega | grind | aesop)

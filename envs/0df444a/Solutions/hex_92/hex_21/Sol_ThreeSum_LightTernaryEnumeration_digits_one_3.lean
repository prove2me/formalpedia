-- Prove2me | solution 3 for ThreeSum.LightTernaryEnumeration.digits_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:23.466677+00:00
-- url     : https://prove2.me/submissions/6855df6b-b825-4d3a-874b-fd92d2143b2d

import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_08.hex_4f.Def_Submission_ThreeSum_LightTernaryEnumeration
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryEnumeration
open Light ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
theorem solution : digits 1 = [0,1] := by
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
  | (try unfold digits; first | rfl | simp_all | ring | omega | grind | aesop)

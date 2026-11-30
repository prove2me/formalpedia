-- Prove2me | solution 1 for ThreeSum.LightTernaryEnumeration.digits_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:36:03.894588+00:00
-- url     : https://prove2.me/submissions/cf930dd6-413a-4d5b-b9a1-998c74626df9

import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_08.hex_4f.Def_Submission_ThreeSum_LightTernaryEnumeration

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryEnumeration
open Light ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightTernaryEnumeration
theorem _root_.solution : digits 1 = [0,1] := by norm_num [digits,List.range_succ]
end ThreeSum.LightTernaryEnumeration

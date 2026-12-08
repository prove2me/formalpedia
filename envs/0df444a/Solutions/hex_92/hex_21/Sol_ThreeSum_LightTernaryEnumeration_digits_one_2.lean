-- Prove2me | solution 2 for ThreeSum.LightTernaryEnumeration.digits_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:41:17.896992+00:00
-- url     : https://prove2.me/submissions/eaa8cc63-2544-48fc-923d-341c2ef85e2a

import Definitions.hex_21.hex_d0.Def_Submission_ThreeSum_LightSubsetEnumeration
import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_08.hex_4f.Def_Submission_ThreeSum_LightTernaryEnumeration
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryEnumeration
open Light ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
theorem solution : digits 1 = [0,1] := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _

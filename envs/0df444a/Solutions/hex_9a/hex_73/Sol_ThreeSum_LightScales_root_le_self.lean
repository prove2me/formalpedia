-- Prove2me | solution 1 for ThreeSum.LightScales.root_le_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:25:58.442581+00:00
-- url     : https://prove2.me/submissions/5dde6081-4b92-455b-99ab-e0535479dd8b

import Definitions.hex_96.hex_36.Def_Submission_ThreeSum_Scales
import Definitions.hex_f5.hex_6d.Def_Submission_ThreeSum_LightSmallDivide
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_5d.hex_cf.Def_Submission_ThreeSum_LightScales

set_option autoImplicit false
open ThreeSum ThreeSum.LightScales
open Light ThreeSum.Scales
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightScales
theorem _root_.solution (m : ℕ) : Nat.nthRoot 3 m ≤ m :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) (Nat.nthRoot 3 m)).trans
    (Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0)))
end ThreeSum.LightScales

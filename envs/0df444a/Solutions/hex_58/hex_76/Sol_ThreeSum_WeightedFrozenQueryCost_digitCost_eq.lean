-- Prove2me | solution 1 for ThreeSum.WeightedFrozenQueryCost.digitCost_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:14:56.628837+00:00
-- url     : https://prove2.me/submissions/ebcc529e-c2ae-48b3-a5ee-dd648896d4b3

import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_24.hex_fe.Def_Submission_Weighted_NearEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_a7.hex_9f.Def_Submission_ThreeSum_TernaryFrozenQueryCost
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost

set_option autoImplicit false
open ThreeSum ThreeSum.WeightedFrozenQueryCost
open Finset WeightedCache WeightedEnumeration
namespace ThreeSum.WeightedFrozenQueryCost
theorem _root_.solution (d : Fin 3) : digitCost d.val = c d := by
  fin_cases d <;> norm_num [digitCost,c]
end ThreeSum.WeightedFrozenQueryCost

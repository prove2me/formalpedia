-- Prove2me | solution 1 for ThreeSum.WeightedFrozenQueryCost.cost_update_drop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:19:13.022459+00:00
-- url     : https://prove2.me/submissions/ff078f83-9373-4f28-8af1-1c6142191362

import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_24.hex_fe.Def_Submission_Weighted_NearEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_a7.hex_9f.Def_Submission_ThreeSum_TernaryFrozenQueryCost
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost
import Theorems.hex_9f.hex_98.Thm_ThreeSum_WeightedFrozenQueryCost_cost_update_loss

set_option autoImplicit false
open ThreeSum ThreeSum.WeightedFrozenQueryCost
open Finset WeightedCache WeightedEnumeration
namespace ThreeSum.WeightedFrozenQueryCost
theorem _root_.solution {N : ℕ} (R : Word N) (i : Fin N) (d : Fin 3)
    (hd : d≤R i) :
    cacheCost (Function.update R i d)=cacheCost R-(digitCost (R i).val-digitCost d.val) := by
  have hh := cost_update_loss R i d hd
  omega
end ThreeSum.WeightedFrozenQueryCost

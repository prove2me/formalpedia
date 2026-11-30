-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.sum_leaf_deletionMass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:14:13.648175+00:00
-- url     : https://prove2.me/submissions/e20dad69-7b27-4269-9ace-7a54e9b6607b

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_a9.hex_99.Thm_FD1D_HierarchicalPolicy_sum_deletionMass

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∑ v : DyadicNode L, deletionMass I a L v = 1 :=
  sum_deletionMass I ha hm le_rfl
end FD1D.HierarchicalPolicy

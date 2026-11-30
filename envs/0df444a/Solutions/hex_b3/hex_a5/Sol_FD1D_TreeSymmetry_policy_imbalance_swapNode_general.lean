-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_imbalance_swapNode_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:03:18.955054+00:00
-- url     : https://prove2.me/submissions/8a68ae70-574e-4bc4-8560-ecd9aae77270

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_68.hex_0f.Thm_FD1D_TreeSymmetry_policy_imbalance_swapNodeWithGap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventorySwap hdL v x)) a d v =
      -HierarchicalPolicy.imbalance (stateAggregate x) a d v :=
  policy_imbalance_swapNodeWithGap
    v (L - (d + 1)) (by omega) x a
end FD1D.TreeSymmetry

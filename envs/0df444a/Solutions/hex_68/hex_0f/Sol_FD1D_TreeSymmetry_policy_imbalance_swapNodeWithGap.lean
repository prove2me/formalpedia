-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_imbalance_swapNodeWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:56:32.930839+00:00
-- url     : https://prove2.me/submissions/f6790925-b66f-46ae-a483-9353c403cc93

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_c0.hex_bf.Thm_FD1D_TreeSymmetry_policy_imbalance_swapNode

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a d v =
      -HierarchicalPolicy.imbalance (stateAggregate x) a d v := by
  subst L
  exact policy_imbalance_swapNode v x a
end FD1D.TreeSymmetry

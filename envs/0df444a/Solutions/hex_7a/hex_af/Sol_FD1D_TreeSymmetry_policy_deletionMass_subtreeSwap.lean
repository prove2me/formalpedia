-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_deletionMass_subtreeSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:42:17.696128+00:00
-- url     : https://prove2.me/submissions/277c1472-682b-4285-bd3a-1d64f84eae06

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_98.hex_2a.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwap
import Theorems.hex_5a.hex_cd.Thm_FD1D_TreeSymmetry_policy_hazard_subtreeSwap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n)
    (w : DyadicNode ((d + 1) + r)) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
        ((d + 1) + r) (subtreeSwap v r w) =
      HierarchicalPolicy.deletionMass (stateAggregate x) a
        ((d + 1) + r) w := by
  unfold HierarchicalPolicy.deletionMass HierarchicalPolicy.inventory
  rw [stateAggregate_count_subtreeSwap v x hrn w,
    policy_hazard_subtreeSwap v x a hrn w]
end FD1D.TreeSymmetry

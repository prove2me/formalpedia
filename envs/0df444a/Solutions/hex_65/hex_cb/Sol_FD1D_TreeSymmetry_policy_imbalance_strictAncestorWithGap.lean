-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_imbalance_strictAncestorWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:44:17.814272+00:00
-- url     : https://prove2.me/submissions/96b046ff-461e-4fa1-9dc6-be88f8488248

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_2e.hex_6b.Thm_FD1D_TreeSymmetry_policy_imbalance_strictAncestor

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
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a k w =
      HierarchicalPolicy.imbalance (stateAggregate x) a k w := by
  subst L
  exact policy_imbalance_strictAncestor v x a hkd w
end FD1D.TreeSymmetry

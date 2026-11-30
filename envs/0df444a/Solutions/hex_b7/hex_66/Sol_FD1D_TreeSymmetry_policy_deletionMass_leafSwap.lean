-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_deletionMass_leafSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:57:46.738635+00:00
-- url     : https://prove2.me/submissions/a25d4c4f-3b01-489b-8916-d9b352bde3bc

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_86.hex_40.Thm_FD1D_TreeSymmetry_policy_deletionMass_leafSwapWithGap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    (w : DyadicNode L) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventorySwap hdL v x)) a L
        (leafSwap hdL v w) =
      HierarchicalPolicy.deletionMass (stateAggregate x) a L w :=
  policy_deletionMass_leafSwapWithGap
    v (L - (d + 1)) (by omega) x a w
end FD1D.TreeSymmetry

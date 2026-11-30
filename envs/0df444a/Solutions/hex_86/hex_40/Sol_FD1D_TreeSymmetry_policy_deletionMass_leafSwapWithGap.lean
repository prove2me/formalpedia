-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_deletionMass_leafSwapWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:50:54.721203+00:00
-- url     : https://prove2.me/submissions/afcf506f-9b1c-431b-a5d4-aceef0af40d0

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_7a.hex_af.Thm_FD1D_TreeSymmetry_policy_deletionMass_subtreeSwap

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
    (w : DyadicNode L) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a L
        (leafSwapWithGap v r hlevel w) =
      HierarchicalPolicy.deletionMass (stateAggregate x) a L w := by
  subst L
  exact policy_deletionMass_subtreeSwap v x a le_rfl w
end FD1D.TreeSymmetry

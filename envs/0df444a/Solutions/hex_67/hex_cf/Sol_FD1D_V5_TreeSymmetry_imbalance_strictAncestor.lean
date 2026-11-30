-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.imbalance_strictAncestor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:23:41.187497+00:00
-- url     : https://prove2.me/submissions/8b9f082c-e483-4d66-b973-ff67fb749fe7

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_b1.hex_b1.Thm_FD1D_V5_TreeSymmetry_deletionMass_aboveSwap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a k w =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a k w := by
  unfold TreePolicy.imbalance
  rw [deletionMass_aboveSwap v x a (by omega) (leftChild w),
    deletionMass_aboveSwap v x a (by omega) (rightChild w)]
end FD1D.V5.TreeSymmetry

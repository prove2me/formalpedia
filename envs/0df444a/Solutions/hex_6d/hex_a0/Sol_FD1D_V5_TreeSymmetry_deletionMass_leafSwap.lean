-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.deletionMass_leafSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:34:57.775154+00:00
-- url     : https://prove2.me/submissions/5d4d600a-e91e-49e3-bd00-0d2700588ce8

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_65.hex_90.Thm_FD1D_V5_TreeSymmetry_deletionMass_leafSwapWithGap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    (w : DyadicNode L) :
    TreePolicy.deletionMass
        (Dynamics.aggregatedInventory
          (inventorySwap hdL v x)) a L
        (leafSwap hdL v w) =
      TreePolicy.deletionMass (Dynamics.aggregatedInventory x) a L w :=
  deletionMass_leafSwapWithGap
    v (L - (d + 1)) (by omega) x a w
end FD1D.V5.TreeSymmetry

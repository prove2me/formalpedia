-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.deletionMass_leafSwapWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:40:27.840722+00:00
-- url     : https://prove2.me/submissions/58684881-da3c-4549-8f97-9b9e9bcd85d1

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_4a.hex_c0.Thm_FD1D_V5_TreeSymmetry_deletionMass_subtreeSwap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    (w : DyadicNode L) :
    TreePolicy.deletionMass
        (Dynamics.aggregatedInventory
          (inventorySwapWithGap v r hlevel x)) a L
        (leafSwapWithGap v r hlevel w) =
      TreePolicy.deletionMass (Dynamics.aggregatedInventory x) a L w := by
  subst L
  exact deletionMass_subtreeSwap v x a le_rfl w
end FD1D.V5.TreeSymmetry

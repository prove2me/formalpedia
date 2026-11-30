-- Prove2me | solution 1 for FD1D.TreeSymmetry.stateAggregate_count_subtreeSwapWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:13:21.458252+00:00
-- url     : https://prove2.me/submissions/906d5728-a142-4a72-9781-67c2f5060f80

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_98.hex_2a.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwap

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
    (x : InventoryState (DyadicNode L) m)
    {s : ℕ} (hsr : s ≤ r) (w : DyadicNode ((d + 1) + s)) :
    (stateAggregate (inventorySwapWithGap v r hlevel x)).count
        ((d + 1) + s) (subtreeSwap v s w) =
      (stateAggregate x).count ((d + 1) + s) w := by
  subst L
  exact stateAggregate_count_subtreeSwap v x hsr w
end FD1D.TreeSymmetry

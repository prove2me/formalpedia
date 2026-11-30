-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.inventory_children
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:01.828127+00:00
-- url     : https://prove2.me/submissions/b8f848e5-f5c1-4e63-8296-241f6387e56f

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m)
    (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    inventory I d v =
      inventory I (d + 1) (leftChild v) +
        inventory I (d + 1) (rightChild v) := by
  unfold inventory
  exact_mod_cast I.count_children d hdL v
end FD1D.HierarchicalPolicy

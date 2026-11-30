-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.deletionMass_children
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:16:03.54349+00:00
-- url     : https://prove2.me/submissions/908ffe3d-e9a1-4b5c-93d2-f32bd4c6e045

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_1b.hex_b7.Thm_FD1D_HierarchicalPolicy_split_add
import Theorems.hex_87.hex_aa.Thm_FD1D_HierarchicalPolicy_deletionMass_leftChild
import Theorems.hex_ca.hex_12.Thm_FD1D_HierarchicalPolicy_deletionMass_rightChild

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (d : ℕ) (hdL : d < L)
    (v : DyadicNode d) :
    deletionMass I a d v =
      deletionMass I a (d + 1) (leftChild v) +
        deletionMass I a (d + 1) (rightChild v) := by
  rw [deletionMass_leftChild I ha d hdL v,
    deletionMass_rightChild I ha d hdL v, ← mul_add, split_add I ha]
  ring
end FD1D.HierarchicalPolicy

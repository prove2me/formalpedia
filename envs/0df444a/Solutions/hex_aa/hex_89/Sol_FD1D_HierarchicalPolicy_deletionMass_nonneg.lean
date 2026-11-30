-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.deletionMass_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:56:13.442332+00:00
-- url     : https://prove2.me/submissions/968db383-5cba-48e8-9c9b-8760b5ae2dd0

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_13.hex_25.Thm_FD1D_HierarchicalPolicy_hazard_pos

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    0 ≤ deletionMass I a d v := by
  exact mul_nonneg (Nat.cast_nonneg _) (hazard_pos I ha hm d hdL v).le
end FD1D.HierarchicalPolicy

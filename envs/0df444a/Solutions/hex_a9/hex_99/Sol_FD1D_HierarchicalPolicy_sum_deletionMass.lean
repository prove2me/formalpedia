-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.sum_deletionMass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:58:39.553078+00:00
-- url     : https://prove2.me/submissions/2cc67480-6397-4018-a443-5c68bcd3d00f

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_44.hex_f5.Thm_FD1D_HierarchicalPolicy_deletionMass_children
import Theorems.hex_1a.hex_73.Thm_FD1D_HierarchicalPolicy_deletionMass_root
import Theorems.hex_c4.hex_63.Thm_FD1D_CoherentTreeLabel_levelSum_eq_root


set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m)
    {d : ℕ} (hdL : d ≤ L) :
    ∑ v, deletionMass I a d v = 1 := by
  let q : CoherentTreeLabel L ℝ :=
    { value := deletionMass I a
      children := deletionMass_children I ha }
  rw [show (∑ v, deletionMass I a d v) = levelSum q.value d by rfl]
  rw [q.levelSum_eq_root hdL]
  exact deletionMass_root I a hm
end FD1D.HierarchicalPolicy

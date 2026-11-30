-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.deletionLabel_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:14:54.37416+00:00
-- url     : https://prove2.me/submissions/41dbe4af-8eef-4a3e-9159-96cef3214d6f

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_aa.hex_89.Thm_FD1D_HierarchicalPolicy_deletionMass_nonneg
import Theorems.hex_a9.hex_99.Thm_FD1D_HierarchicalPolicy_sum_deletionMass


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    deletionLabel a x d v ≤ 1 := by
  rw [← HierarchicalPolicy.sum_deletionMass
    (aggregatedInventory x) ha hm hdL]
  exact Finset.single_le_sum
    (fun w _ =>
      HierarchicalPolicy.deletionMass_nonneg
        (aggregatedInventory x) ha hm hdL w)
    (Finset.mem_univ v)
end FD1D.HierarchicalDynamics

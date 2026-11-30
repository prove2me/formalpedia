-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateRemainder_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:59:50.752636+00:00
-- url     : https://prove2.me/submissions/f6d36b19-c473-44a7-adf5-b7c51e0c52de

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_91.hex_5f.Thm_FD1D_HierarchicalDynamics_deletionLabel_le_one
import Theorems.hex_cd.hex_0d.Thm_FD1D_nodeMass_nonneg


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ stateRemainder a x := by
  unfold stateRemainder potentialRemainder
  apply Finset.sum_nonneg
  intro d hd
  have hdL : d < L := Finset.mem_range.mp hd
  apply Finset.sum_nonneg
  intro v hv
  have hq :=
    deletionLabel_le_one a ha hm x
      (show d + 1 ≤ L by omega) v
  have hp := nodeMass_nonneg (d + 1) v
  positivity
end FD1D.HierarchicalDynamics

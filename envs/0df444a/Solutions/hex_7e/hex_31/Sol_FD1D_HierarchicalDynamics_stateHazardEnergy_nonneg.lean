-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateHazardEnergy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:51:48.433864+00:00
-- url     : https://prove2.me/submissions/e4eaf001-610c-4d14-b460-bb02323985ea

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Theorems.hex_cd.hex_0d.Thm_FD1D_nodeMass_nonneg


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution (a : ℝ)
    (x : InventoryState (DyadicNode L) m) (d : ℕ) :
    0 ≤ stateHazardEnergy a x d := by
  unfold stateHazardEnergy hazardEnergy weightedLevel
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (nodeMass_nonneg d v) (sq_nonneg _)
end FD1D.HierarchicalDynamics

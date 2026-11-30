-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateHazardEnergy_root
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:53:07.940602+00:00
-- url     : https://prove2.me/submissions/e457b60a-88ae-4293-9fa9-4860215cf4ae

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_70.hex_0f.Thm_FD1D_hazardEnergy_root
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root



set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution (a : ℝ)
    (x : InventoryState (DyadicNode L) m) :
    stateHazardEnergy a x 0 = 1 / (m : ℝ) ^ 2 := by
  rw [stateHazardEnergy, hazardEnergy_root]
  change (HierarchicalPolicy.hazard (aggregatedInventory x) a 0 dyadicRoot) ^ 2 =
    1 / (m : ℝ) ^ 2
  rw [HierarchicalPolicy.hazard_root]
  ring
end FD1D.HierarchicalDynamics

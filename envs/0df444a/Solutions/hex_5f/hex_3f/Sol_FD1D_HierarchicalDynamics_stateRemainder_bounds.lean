-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateRemainder_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:15:25.466229+00:00
-- url     : https://prove2.me/submissions/1fe1d344-8ec7-42c8-b4a2-aca60743b069

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_98.hex_9f.Thm_FD1D_HierarchicalDynamics_stateRemainder_nonneg
import Theorems.hex_73.hex_81.Thm_FD1D_HierarchicalDynamics_stateRemainder_le_sum_hazardEnergy
import Theorems.hex_03.hex_86.Thm_FD1D_HierarchicalDynamics_sum_stateHazardEnergy_le_depth_mul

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
    0 ≤ stateRemainder a x ∧
      stateRemainder a x ≤
        ∑ d ∈ Finset.range L, stateHazardEnergy a x (d + 1) ∧
      (∑ d ∈ Finset.range L, stateHazardEnergy a x (d + 1)) ≤
        (L : ℝ) * stateHazardEnergy a x L :=
  ⟨stateRemainder_nonneg a ha hm x,
    stateRemainder_le_sum_hazardEnergy a ha hm x,
    sum_stateHazardEnergy_le_depth_mul a ha x⟩
end FD1D.HierarchicalDynamics

-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateDrift_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:06:13.101476+00:00
-- url     : https://prove2.me/submissions/72380fa2-9a3a-483d-ac8b-301e18228a2f

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_3d.hex_06.Thm_FD1D_V5_TreePolicy_deterministic_aggregate_estimate


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateDrift a x ≥
      a / 1000 * stateRateEnergy a x L +
        stateTransportEnergy a x / (1000 * a) -
        501 * a / (1000 * (m : ℝ) ^ 2) := by
  exact TreePolicy.deterministic_aggregate_estimate
    (aggregatedInventory x) ha hm
end FD1D.V5.Dynamics

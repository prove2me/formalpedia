-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateRateEnergy_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:06:24.19705+00:00
-- url     : https://prove2.me/submissions/6c68d739-8291-418c-8142-0ce2a86cd04d

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_67.hex_27.Thm_FD1D_V5_TreePolicy_rateEnergy_mono


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d < L) :
    stateRateEnergy a x d ≤ stateRateEnergy a x (d + 1) :=
  TreePolicy.rateEnergy_mono (aggregatedInventory x) ha hm hdL
end FD1D.V5.Dynamics

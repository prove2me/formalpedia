-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateDyadicMass_leafMass_eq_deletionRule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:46:22.49213+00:00
-- url     : https://prove2.me/submissions/28bce48e-ae44-41d4-99c1-e6435f4346a7

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Theorems.hex_a3.hex_15.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_leafMass_eq_deletionRule
import Theorems.hex_f7.hex_cc.Thm_FD1D_V5_Transport_stateDyadicMass_leafMass_eq_deletionRule


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateDyadicMass a x).leafMass w =
      (deletionRule a ha hm).prob x w :=
  Transport.stateDyadicMass_leafMass_eq_deletionRule a ha hm x w
end FD1D.V5.Dynamics

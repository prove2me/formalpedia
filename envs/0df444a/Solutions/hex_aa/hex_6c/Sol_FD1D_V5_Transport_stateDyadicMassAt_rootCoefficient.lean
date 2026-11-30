-- Prove2me | solution 1 for FD1D.V5.Transport.stateDyadicMassAt_rootCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:20:54.617454+00:00
-- url     : https://prove2.me/submissions/061d8baf-0476-4662-98f2-75f0cd3b455e

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    {d k : ℕ} (hdk : d + (k + 1) ≤ L) (v : DyadicNode d) :
    (stateDyadicMassAt a x (d + 1) k (leftChild v)).total -
        (stateDyadicMassAt a x (d + 1) k (rightChild v)).total =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a d v := by
  rw [stateDyadicMassAt_total a x (by omega),
    stateDyadicMassAt_total a x (by omega)]
  rfl
end FD1D.V5.Transport

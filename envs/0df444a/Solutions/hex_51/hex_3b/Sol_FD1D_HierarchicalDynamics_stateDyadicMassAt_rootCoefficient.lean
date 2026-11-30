-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateDyadicMassAt_rootCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:46:22.257841+00:00
-- url     : https://prove2.me/submissions/f699ef9d-bce1-4ce7-af7c-c854b5ea0be9

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m)
    {d k : ℕ} (hdk : d + (k + 1) ≤ L) (v : DyadicNode d) :
    (stateDyadicMassAt a x (d + 1) k (leftChild v)).total -
        (stateDyadicMassAt a x (d + 1) k (rightChild v)).total =
      HierarchicalPolicy.imbalance (aggregatedInventory x) a d v := by
  rw [stateDyadicMassAt_total a ha x (by omega),
    stateDyadicMassAt_total a ha x (by omega)]
  rfl
end FD1D.HierarchicalDynamics

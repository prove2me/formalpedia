-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateDyadicMass_haarSeries_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:51:50.128987+00:00
-- url     : https://prove2.me/submissions/7b9bc1ea-a53a-4817-be86-4ccacea7c3c5

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Theorems.hex_3c.hex_c1.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_nodeCoefficient
import Theorems.hex_f7.hex_5d.Thm_FD1D_DyadicMass_haarSeries_eq_haarCombination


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
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (stateDyadicMass a x).haarSeries z =
      haarCombination (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
        (fun i : CompleteHaarNode L => HierarchicalPolicy.imbalance
          (aggregatedInventory x) a i.1.val i.2) z := by
  rw [(stateDyadicMass a x).haarSeries_eq_haarCombination hz.1 hz.2]
  apply congrFun
  congr 1
  funext i
  exact stateDyadicMass_nodeCoefficient a ha x i
end FD1D.HierarchicalDynamics

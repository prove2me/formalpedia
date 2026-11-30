-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateActualCost_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:54:47.974479+00:00
-- url     : https://prove2.me/submissions/fe6b5621-abfc-4748-9640-477b9e4b48bb

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Theorems.hex_a3.hex_15.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_leafMass_eq_deletionRule
import Theorems.hex_9a.hex_8c.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_haarSeries_eq
import Theorems.hex_ea.hex_72.Thm_FD1D_DyadicMass_quantile_discrepancy_eq_haar
import Theorems.hex_3c.hex_10.Thm_FD1D_SupplyConfiguration_expectedActualDistance_le_one_cell_of_deletionRule

section
namespace FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
namespace HierarchicalDynamics
variable {L m : ℕ}
private theorem stateDiscrepancyArea_eq_haarArea
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    cdfTransportArea
        (fun z => (stateDyadicMass a x).piecewiseCDF z - z) =
      cdfTransportArea
        (haarCombination (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) (stateHaarCoefficient a x)) := by
  unfold cdfTransportArea
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  apply congrArg abs
  calc
    (stateDyadicMass a x).piecewiseCDF z - z =
        (stateDyadicMass a x).haarSeries z :=
      (stateDyadicMass a x).quantile_discrepancy_eq_haar
        (stateDyadicMass_isProbability a ha hm x) hz
    _ = haarCombination (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) (stateHaarCoefficient a x) z := by
      unfold stateHaarCoefficient
      exact stateDyadicMass_haarSeries_eq a ha x hz
end HierarchicalDynamics
end
end FD1D
end

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (fallback : Fin m) :
    C.expectedActualDistance (stateDyadicMass a C.countState) fallback ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        cdfTransportArea
          (haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L))
            (stateHaarCoefficient a C.countState)) := by
  calc
    C.expectedActualDistance (stateDyadicMass a C.countState) fallback ≤
        dyadicCellWidth L +
          cdfTransportArea (fun z =>
            (stateDyadicMass a C.countState).piecewiseCDF z - z) := by
      exact C.expectedActualDistance_le_one_cell_of_deletionRule
        (stateDyadicMass a C.countState)
        (stateDyadicMass_isProbability a ha hm C.countState)
        (deletionRule a ha hm)
        (stateDyadicMass_leafMass_eq_deletionRule a ha hm C.countState)
        fallback
    _ = _ := by
      rw [stateDiscrepancyArea_eq_haarArea a ha hm C.countState]
      rfl
end FD1D.HierarchicalDynamics

-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateCellCost_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:53:52.68209+00:00
-- url     : https://prove2.me/submissions/ae79bc53-c3b0-400a-b2cf-89b61a3b41ad

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Theorems.hex_9a.hex_8c.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_haarSeries_eq
import Theorems.hex_df.hex_0c.Thm_FD1D_DyadicMass_quantile_cost_within_leaf
import Theorems.hex_ea.hex_72.Thm_FD1D_DyadicMass_quantile_discrepancy_eq_haar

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
    (x : InventoryState (DyadicNode L) m) :
    stateCellCost a ha hm x ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
      cdfTransportArea
        (haarCombination (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) (stateHaarCoefficient a x)) := by
  calc
    stateCellCost a ha hm x ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
        cdfTransportArea
          (fun z => (stateDyadicMass a x).piecewiseCDF z - z) := by
      exact (stateDyadicMass a x).quantile_cost_within_leaf
        (stateDyadicMass_isProbability a ha hm x)
    _ = _ := by
      rw [stateDiscrepancyArea_eq_haarArea a ha hm x]
end FD1D.HierarchicalDynamics

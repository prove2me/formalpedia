-- Prove2me | solution 1 for FD1D.V5.Transport.stateCellCost_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:53:22.904605+00:00
-- url     : https://prove2.me/submissions/96232ccf-d332-47b9-b4c0-115a86c05798

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_cf.hex_61.Thm_FD1D_V5_Transport_stateDyadicMass_cdf_sub_id_eq
import Theorems.hex_df.hex_0c.Thm_FD1D_DyadicMass_quantile_cost_within_leaf


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateCellCost a ha hm x ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        cdfTransportArea
          (haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L))
            (stateHaarCoefficient a x)) := by
  calc
    stateCellCost a ha hm x ≤
        1 / ((2 ^ L : ℕ) : ℝ) +
          cdfTransportArea (fun z =>
            (stateDyadicMass a x).piecewiseCDF z - z) := by
      exact (stateDyadicMass a x).quantile_cost_within_leaf
        (stateDyadicMass_isProbability a ha hm x)
    _ = _ := by
      congr 1
      unfold cdfTransportArea
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      change
        |(stateDyadicMass a x).piecewiseCDF z - z| =
          |haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L))
            (stateHaarCoefficient a x) z|
      rw [stateDyadicMass_cdf_sub_id_eq a ha hm x hz]
end FD1D.V5.Transport

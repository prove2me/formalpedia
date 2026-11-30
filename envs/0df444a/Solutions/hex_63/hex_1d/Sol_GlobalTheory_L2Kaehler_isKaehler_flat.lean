-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.isKaehler_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:20:09.420598+00:00
-- url     : https://prove2.me/submissions/914065af-3b27-4bd4-8e28-fb3d5068086a

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_91.hex_ec.Thm_GlobalTheory_L2Kaehler_push_flat
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
open ReciprocityTheory.L2DbarEstimates.Y.ExponentialProfileBounds
namespace GlobalTheory.L2Kaehler
theorem _root_.solution : IsKaehler (atlas n) (fun _ _ => 1) where
  smooth _ _ _ := contDiffOn_const
  posDef _ _ _ := Matrix.PosDef.one
  trans _ _ y _ _ ξ := by rw [push_flat]
  closed _ _ _ _ _ _ := by simp [wd]
end GlobalTheory.L2Kaehler

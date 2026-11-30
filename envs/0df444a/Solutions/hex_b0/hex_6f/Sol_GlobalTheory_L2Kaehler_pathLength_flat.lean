-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.pathLength_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:09:28.863129+00:00
-- url     : https://prove2.me/submissions/2305a6b9-1188-41ee-a635-5ff8be025d21

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_L2Kaehler_herm_one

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
theorem _root_.solution (γ : ℝ → V n) :
    pathLength (atlas n) (fun _ _ => 1) γ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ := by
  refine lintegral_congr fun t => ?_
  rw [herm_one, ← ofReal_norm_eq_enorm, EuclideanSpace.norm_eq]
  rfl
end GlobalTheory.L2Kaehler

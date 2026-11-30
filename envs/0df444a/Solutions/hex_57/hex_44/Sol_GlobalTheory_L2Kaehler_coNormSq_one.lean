-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.coNormSq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:20.009277+00:00
-- url     : https://prove2.me/submissions/c190d4e4-f027-4539-b321-1c1573882112

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_L2Kaehler_coNormSq_eq_herm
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
namespace GlobalTheory.L2Kaehler
theorem _root_.solution (v : Fin n → ℂ) : coNormSq 1 v = ∑ k, ‖v k‖ ^ 2 := by
  rw [coNormSq_eq_herm, inv_one, herm_one]
end GlobalTheory.L2Kaehler

-- Prove2me | solution 2 for GlobalTheory.L2Kaehler.coNormSq_eq_herm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:18.137049+00:00
-- url     : https://prove2.me/submissions/d3d78e68-2929-4e09-8ac8-cba7595900fb

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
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
theorem solution (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    coNormSq H v = herm H⁻¹ v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

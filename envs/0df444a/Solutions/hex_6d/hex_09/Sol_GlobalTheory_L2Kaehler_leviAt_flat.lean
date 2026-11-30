-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.leviAt_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:09:21.045424+00:00
-- url     : https://prove2.me/submissions/c7353b37-6bd9-40aa-8fb0-110a3e807399

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_L2Kaehler_herm_one
import Theorems.hex_be.hex_28.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_norm_sq_eq__466fb63a3492
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_ea.hex_90.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_contDiff_coord
import Theorems.hex_58.hex_82.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_differentiable_coord
import Theorems.hex_79.hex_b5.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_hasFDerivAt_coord
import Theorems.hex_96.hex_e5.Thm_ReciprocityTheory_L2DbarEstimates_contDiffAt_normSq_comp
import Theorems.hex_16.hex_ea.Thm_ReciprocityTheory_L2DbarEstimates_leviV_normSq_comp
import Theorems.hex_3b.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_leviV_ofReal_sum
import Theorems.hex_d3.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_wd_of_differentiableAt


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
theorem _root_.solution (y : V n) (ξ : Fin n → ℂ) :
    (atlas n).leviAt () (fun x => (atlas n).ph 0 () x + ‖x‖ ^ 2) y ξ = herm 1 ξ := by
  have hf : (fun v : V n => ((((atlas n).ph 0 () (((atlas n).chart ()).symm v) +
      ‖((atlas n).chart ()).symm v‖ ^ 2 : ℝ)) : ℂ)) =
      fun v => ((∑ k, Complex.normSq (v k) : ℝ) : ℂ) := by
    funext v; simp [ExponentialProfileBounds.atlas, norm_sq_eq', Complex.normSq_eq_norm_sq]
  simp only [WeightedAtlas.leviAt]
  rw [hf, leviV_ofReal_sum (fun k => contDiffAt_normSq_comp (contDiff_coord k).contDiffAt),
    herm_one, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : ∀ j, wd n j (fun v : V n => v m) y = if m = j then 1 else 0 := by
    intro j
    rw [wd_of_differentiableAt (differentiable_coord m y), (hasFDerivAt_coord m y).fderiv]
    simp [bas]
  rw [leviV_normSq_comp (contDiff_coord m).contDiffAt]
  change (((Complex.normSq (∑ j, wd n j (fun v : V n => v m) y * ξ j)) : ℝ) : ℂ).re = _
  simp [this, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
end GlobalTheory.L2Kaehler

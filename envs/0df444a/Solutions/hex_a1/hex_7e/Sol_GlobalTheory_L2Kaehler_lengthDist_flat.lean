-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.lengthDist_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:23:03.559337+00:00
-- url     : https://prove2.me/submissions/27257675-46ab-4030-8eb8-807dfbca5fad

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_b0.hex_6f.Thm_GlobalTheory_L2Kaehler_pathLength_flat
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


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
theorem _root_.solution (x y : V n) : lengthDist (atlas n) (fun _ _ => 1) x y = edist x y := by
  refine le_antisymm ?_ ?_
  · have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hc : ContDiff ℝ 1 (fun s : ℝ => x + s • (y - x)) := by fun_prop
    refine iInf_le_of_le (fun s : ℝ => x + s • (y - x)) (iInf_le_of_le
      ⟨hc.continuous.continuousOn, fun _ => hc.contDiffOn⟩
      (iInf_le_of_le (by simp) (iInf_le_of_le (by simp) ?_)))
    rw [pathLength_flat]
    simp [(hd _).deriv, edist_comm x y, edist_eq_enorm_sub]
  · refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun h0 => le_iInf fun h1 => ?_
    have h := hγ.2 ()
    have hs : Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' ((atlas n).chart ()).source = Set.Icc 0 1 := by
      simp [ExponentialProfileBounds.atlas]
    rw [hs] at h
    have := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (f := γ) h zero_le_one
    rwa [pathLength_flat, edist_comm, edist_eq_enorm_sub, ← h0, ← h1]
end GlobalTheory.L2Kaehler

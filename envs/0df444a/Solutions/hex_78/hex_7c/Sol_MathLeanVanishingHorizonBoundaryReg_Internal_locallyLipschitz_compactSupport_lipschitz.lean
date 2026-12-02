-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.locallyLipschitz_compactSupport_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:19:37.3245+00:00
-- url     : https://prove2.me/submissions/a6e34aeb-cd3d-45af-8ce9-738354c15611

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz

set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
omit [NormedSpace ℝ E] [NormedSpace ℝ F]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution [ProperSpace E]
    {f : E → F} (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ K, LipschitzWith K f := by
  obtain ⟨R, hR, hsupp⟩ := hc.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) (R + 1)) hf.locallyLipschitzOn
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  let C := max K (Real.toNNReal M)
  have hCK : (K : ℝ) ≤ C := NNReal.coe_le_coe.mpr (le_max_left _ _)
  have hCM : M ≤ (C : ℝ) := by
    simpa only [Real.coe_toNNReal M hM0] using
      (NNReal.coe_le_coe.mpr (le_max_right K (Real.toNNReal M)))
  have hfar : ∀ x y : E, y ∉ Metric.closedBall 0 (R + 1) →
      dist (f x) (f y) ≤ (C : ℝ) * dist x y := by
    intro x y hy
    have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy
      (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one)
        (Metric.ball_subset_closedBall (hsupp h))))
    rw [hfy, dist_zero_right]
    by_cases hx : x ∈ tsupport f
    · have hxR : dist x 0 < R := hsupp hx
      have hyR : R + 1 < dist y 0 := lt_of_not_ge hy
      have hxy : 1 ≤ dist x y := by
        have htri := dist_triangle y x (0 : E)
        rw [dist_comm y x] at htri
        linarith
      exact (hM x).trans (hCM.trans (le_mul_of_one_le_right (NNReal.coe_nonneg C) hxy))
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact mul_nonneg (NNReal.coe_nonneg C) dist_nonneg
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall 0 (R + 1)
  · by_cases hy : y ∈ Metric.closedBall 0 (R + 1)
    · exact (hK.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hCK dist_nonneg)
    · exact hfar x y hy
  · simpa only [dist_comm] using hfar y x hx
end MathLeanVanishingHorizonBoundaryReg.Internal

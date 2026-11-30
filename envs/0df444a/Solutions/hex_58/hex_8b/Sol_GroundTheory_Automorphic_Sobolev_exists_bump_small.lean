-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_bump_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:48:08.803481+00:00
-- url     : https://prove2.me/submissions/0c430a92-e565-455f-9f5a-92e7e5174c8a

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_b8.hex_58.Thm_GroundTheory_Automorphic_Sobolev_integral_norm_bump_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution [Nontrivial E] (x₀ : E) {C r₀ : ℝ} (hC : 0 ≤ C) (hr₀ : 0 < r₀) :
    ∃ r, ∃ hr : 0 < r, r ≤ r₀ ∧ (∫ x, ‖bump x₀ hr x‖) * C ≤ 1 / 4 := by
  set V := volume.real (Metric.ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set r := min r₀ (min (1 / 2) (1 / (8 * (C + 1) * (V + 1))))
  have hr : 0 < r := lt_min hr₀ (lt_min (by norm_num) (by positivity))
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  have hr2 : 2 * r ≤ 1 := by
    have : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr3 : r ≤ 1 / (8 * (C + 1) * (V + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hvol : volume.real (Metric.closedBall x₀ (2 * r)) ≤ 2 * r * V := by
    rw [Measure.addHaar_real_closedBall _ _ (by linarith)]
    gcongr
    calc (2 * r) ^ Module.finrank ℝ E ≤ (2 * r) ^ 1 := pow_le_pow_of_le_one (by linarith) hr2 hn
      _ = 2 * r := pow_one _
  calc (∫ x, ‖bump x₀ hr x‖) * C ≤ (2 * r * V) * C := by
        gcongr; exact (integral_norm_bump_le x₀ hr).trans hvol
    _ ≤ (2 * (1 / (8 * (C + 1) * (V + 1))) * V) * C := by gcongr
    _ = (1 / 4) * ((V / (V + 1)) * (C / (C + 1))) := by field_simp; ring
    _ ≤ (1 / 4) * (1 * 1) := by
        gcongr
        · rw [div_le_one (by linarith)]; linarith
        · rw [div_le_one (by linarith)]; linarith
    _ = 1 / 4 := by ring
end GroundTheory.Automorphic.Sobolev

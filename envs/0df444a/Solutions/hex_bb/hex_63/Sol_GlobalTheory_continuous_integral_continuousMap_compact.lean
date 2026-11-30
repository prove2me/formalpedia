-- Prove2me | solution 1 for GlobalTheory.continuous_integral_continuousMap_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:37:52.499251+00:00
-- url     : https://prove2.me/submissions/77063bc4-2a3c-4aca-a21b-dd4a6ec536dc

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsProbabilityMeasure μ] :
    Continuous (fun F : C(K, ℂ) => ∫ q, F q ∂μ) := by
  have hint : ∀ F : C(K, ℂ), Integrable F μ := fun F =>
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun F G => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (hint F) (hint G)]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun q => F q - G q) (C := dist F G)
    (Filter.Eventually.of_forall fun q => by
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist q)
  simpa using this
end GlobalTheory

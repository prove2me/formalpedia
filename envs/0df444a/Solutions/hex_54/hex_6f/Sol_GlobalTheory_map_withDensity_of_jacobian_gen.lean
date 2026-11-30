-- Prove2me | solution 1 for GlobalTheory.map_withDensity_of_jacobian_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:22.788514+00:00
-- url     : https://prove2.me/submissions/aa2f37ad-0ec3-4882-8cc3-f8772a726513

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_98.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapWithDensityOfJacobianComplexMatrices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (J : E → ℝ) (ψ : E → E) (hψ : Continuous ψ)
    (hb : Function.Bijective ψ)
    (h : ∀ B, ∃ P : E →L[ℝ] E, HasFDerivAt ψ P B ∧ |P.det| * J (ψ B) = J B) :
    Measure.map ψ (μ.withDensity fun B => ENNReal.ofReal (J B)) =
      μ.withDensity fun B => ENNReal.ofReal (J B) := by

  choose P hP hJ using h
  have hm : Measurable ψ := hψ.measurable
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ hA, withDensity_apply _ (hm hA)]
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hm hA)
    (fun x _ => (hP x).hasFDerivWithinAt) hb.injective.injOn (fun y => ENNReal.ofReal (J y))
  rw [Set.image_preimage_eq A hb.surjective] at hcv
  rw [hcv]
  refine lintegral_congr (fun x => ?_)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hJ x]
end GlobalTheory

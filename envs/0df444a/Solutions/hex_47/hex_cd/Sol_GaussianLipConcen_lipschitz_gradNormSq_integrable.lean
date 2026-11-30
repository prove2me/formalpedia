-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_gradNormSq_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:04.965694+00:00
-- url     : https://prove2.me/submissions/95c73433-e617-4119-a1d5-032e9ed1fd07

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_58.hex_f8.Thm_GaussianLipConcen_lipschitz_gradNormSq_bound
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
namespace GaussianLipConcen
theorem _root_.solution {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_C1 : ContDiff ℝ 1 f) :
    Integrable (fun x => GaussianLSI.gradNormSq n f x) (stdGaussianPi n) := by
  apply Integrable.mono' (integrable_const (L^2))
  · -- Measurability
    apply Measurable.aestronglyMeasurable
    unfold GaussianLSI.gradNormSq
    apply Finset.measurable_sum
    intro i _
    apply Measurable.pow
    · unfold GaussianLSI.partialDeriv
      -- Continuous functions are measurable
      have hf_cont : Continuous (fderiv ℝ f) := (hf_C1.fderiv_right (m := 0) le_rfl).continuous
      -- Evaluation at a fixed vector is a continuous linear map
      have h_eval_cont : Continuous (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1) |>.continuous
      exact (h_eval_cont.comp hf_cont).measurable
    · exact measurable_const
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    have h_nn : 0 ≤ GaussianLSI.gradNormSq n f x := by
      unfold GaussianLSI.gradNormSq
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [abs_of_nonneg h_nn]
    exact lipschitz_gradNormSq_bound hL hf_lip hf_C1 x
end GaussianLipConcen

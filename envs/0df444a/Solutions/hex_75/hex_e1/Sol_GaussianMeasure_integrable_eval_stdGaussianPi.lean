-- Prove2me | solution 1 for GaussianMeasure.integrable_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:03.85112+00:00
-- url     : https://prove2.me/submissions/263b07da-4495-4bcc-8165-82cc88cafcf4

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_7e.hex_6e.Thm_GaussianMeasure_map_eval_stdGaussianPi
import Theorems.hex_1f.hex_68.Thm_GaussianMeasure_integrable_id_gaussianReal

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => w i) (stdGaussianPi n) := by
  have h : Integrable id (gaussianReal 0 1) := integrable_id_gaussianReal one_ne_zero
  have hmeas : AEMeasurable (fun w : Fin n → ℝ => w i) (stdGaussianPi n) :=
    (measurable_pi_apply i).aemeasurable
  rw [show (fun w : Fin n → ℝ => w i) = id ∘ (fun w => w i) from rfl]
  have hg : AEStronglyMeasurable id ((stdGaussianPi n).map (fun w => w i)) := by
    rw [map_eval_stdGaussianPi i]
    exact measurable_id.aestronglyMeasurable
  rw [← integrable_map_measure hg hmeas, map_eval_stdGaussianPi i]
  exact h
end GaussianMeasure

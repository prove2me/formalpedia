-- Prove2me | solution 1 for GaussianSobolev.cutoff_product_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:44.15336+00:00
-- url     : https://prove2.me/submissions/9125ce42-8c05-43c9-8ca4-0890be828acc

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_47.hex_cd.Thm_GaussianSobolev_smoothCutoffR_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_cont : Continuous f) : Continuous (f * smoothCutoffR R) := by
  apply Continuous.mul hf_cont
  exact (smoothCutoffR_contDiff hR).continuous
end GaussianSobolev

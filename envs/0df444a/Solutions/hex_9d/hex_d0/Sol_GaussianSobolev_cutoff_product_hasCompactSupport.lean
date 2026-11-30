-- Prove2me | solution 1 for GaussianSobolev.cutoff_product_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:45.178923+00:00
-- url     : https://prove2.me/submissions/912a88c5-e308-412c-a0c0-9557c6e08201

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_15.hex_ff.Thm_GaussianSobolev_cutoff_product_support

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (f * smoothCutoffR R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
  intro x hx
  exact cutoff_product_support hR (subset_closure hx)
end GaussianSobolev

-- Prove2me | solution 1 for GaussianSobolev.mollify_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:26.336034+00:00
-- url     : https://prove2.me/submissions/6e5658e9-4cf9-4115-a5f9-994d6e724d46

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_98.hex_c0.Thm_GaussianSobolev_mollify_eq_convolution
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff
import Theorems.hex_45.hex_df.Thm_GaussianSobolev_stdMollifierPi_hasCompactSupport


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {g : E n → ℝ} (_hg : HasCompactSupport g)
    (hg_int : LocallyIntegrable g volume) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε g) := by
  rw [mollify_eq_convolution g]
  apply HasCompactSupport.contDiff_convolution_right mulLR
  · exact stdMollifierPi_hasCompactSupport hε
  · exact hg_int
  · exact stdMollifierPi_contDiff hε
end GaussianSobolev

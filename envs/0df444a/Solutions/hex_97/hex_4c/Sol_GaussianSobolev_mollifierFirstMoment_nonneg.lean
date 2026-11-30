-- Prove2me | solution 1 for GaussianSobolev.mollifierFirstMoment_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:02.354286+00:00
-- url     : https://prove2.me/submissions/cbd74882-1f03-4c5b-b910-1300c06048e2

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : 0 ≤ mollifierFirstMoment n := by
  unfold mollifierFirstMoment
  apply integral_nonneg
  intro z
  exact mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg 1 one_pos z)
end GaussianSobolev

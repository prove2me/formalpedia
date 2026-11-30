-- Prove2me | solution 1 for GaussianSobolev.mollify_const_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:21.637765+00:00
-- url     : https://prove2.me/submissions/a9e22c01-8513-43b6-b336-ced498c95896

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff
import Theorems.hex_45.hex_df.Thm_GaussianSobolev_stdMollifierPi_hasCompactSupport


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {c : ℝ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : E n => c * stdMollifierPi n ε y) volume :=
  Integrable.const_mul ((stdMollifierPi_contDiff hε).continuous.integrable_of_hasCompactSupport
    (stdMollifierPi_hasCompactSupport hε)) c
end GaussianSobolev

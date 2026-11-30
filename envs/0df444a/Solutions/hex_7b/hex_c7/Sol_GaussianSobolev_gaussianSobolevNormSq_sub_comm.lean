-- Prove2me | solution 1 for GaussianSobolev.gaussianSobolevNormSq_sub_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:14.997072+00:00
-- url     : https://prove2.me/submissions/45b6f14d-3103-4ca7-a75a-58a30988bfa5

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_78.hex_27.Thm_GaussianSobolev_gaussianSobolevNormSq_neg

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f g : E n → ℝ) (γ : Measure (E n)) :
    GaussianSobolevNormSq n (f - g) γ = GaussianSobolevNormSq n (g - f) γ := by
  have h : f - g = -(g - f) := by
    ext x
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [h, gaussianSobolevNormSq_neg]
end GaussianSobolev

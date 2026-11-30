-- Prove2me | solution 1 for GaussianSobolevReal.smoothCutoffRReal_eq_one_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:17.738199+00:00
-- url     : https://prove2.me/submissions/06c4a79a-7b28-4a23-a398-eeffd39d4888

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_54.hex_af.Thm_GaussianSobolev_smoothCutoff_eq_one_of_le


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : |x| ≤ R) : smoothCutoffRReal R x = 1 := by
  unfold smoothCutoffRReal
  apply GaussianSobolev.smoothCutoff_eq_one_of_le
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hR.le)]
  exact div_le_one_of_le₀ hx hR.le
end GaussianSobolevReal

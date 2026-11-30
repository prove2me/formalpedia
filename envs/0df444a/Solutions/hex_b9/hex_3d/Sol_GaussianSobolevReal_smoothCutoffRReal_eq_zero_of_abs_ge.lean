-- Prove2me | solution 1 for GaussianSobolevReal.smoothCutoffRReal_eq_zero_of_abs_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:19.143144+00:00
-- url     : https://prove2.me/submissions/29c088b1-e771-4f1e-a045-a083d3374ad6

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_0f.hex_cc.Thm_GaussianSobolev_smoothCutoff_eq_zero_of_ge


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : 2 * R ≤ |x|) : smoothCutoffRReal R x = 0 := by
  unfold smoothCutoffRReal
  apply GaussianSobolev.smoothCutoff_eq_zero_of_ge
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hR.le)]
  calc 2 = 2 * R / R := by field_simp
    _ ≤ |x| / R := div_le_div_of_nonneg_right hx hR.le
end GaussianSobolevReal

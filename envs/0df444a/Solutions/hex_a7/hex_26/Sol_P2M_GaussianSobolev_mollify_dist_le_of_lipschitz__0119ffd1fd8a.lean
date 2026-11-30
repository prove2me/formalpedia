-- Prove2me | solution 1 for P2M_GaussianSobolev_mollify_dist_le_of_lipschitz__0119ffd1fd8a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:54:11.30691+00:00
-- url     : https://prove2.me/submissions/45bb80af-9141-484f-9ca2-019c065bb326

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_68.hex_2b.Thm_GaussianSobolev_mollify_dist_le_of_lipschitz
import Theorems.hex_b3.hex_dd.Thm_GaussianSobolev_integral_norm_mul_stdMollifierPi_le

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    dist (mollify ε f x) (f x) ≤ L * ε * Real.sqrt n := by
  calc dist (mollify ε f x) (f x)
      ≤ L * ∫ z : E n, ‖z‖ * stdMollifierPi n ε z := mollify_dist_le_of_lipschitz hε hf x
    _ ≤ L * (ε * Real.sqrt n) := by
        apply mul_le_mul_of_nonneg_left (integral_norm_mul_stdMollifierPi_le hε)
        exact NNReal.coe_nonneg L
    _ = L * ε * Real.sqrt n := by ring
end GaussianSobolev

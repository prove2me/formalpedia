-- Prove2me | solution 1 for GaussianSobolev.integral_norm_mul_stdMollifierPi_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:23.778921+00:00
-- url     : https://prove2.me/submissions/4276c713-b098-4a07-aaad-ec11e130c029

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_60.hex_b2.Thm_GaussianSobolev_mollify_const_integrable
import Theorems.hex_aa.hex_50.Thm_GaussianSobolev_stdMollifierPi_integral_eq_one
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg
import Theorems.hex_70.hex_80.Thm_GaussianSobolev_stdMollifierPi_tsupport_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    ∫ z : E n, ‖z‖ * stdMollifierPi n ε z ≤ ε * Real.sqrt n := by
  calc ∫ z : E n, ‖z‖ * stdMollifierPi n ε z
      ≤ ∫ z : E n, (ε * Real.sqrt n) * stdMollifierPi n ε z := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun z => mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg ε hε z)
        · exact mollify_const_integrable hε
        · apply ae_of_all _
          intro z
          by_cases hz : z ∈ tsupport (stdMollifierPi n ε)
          · -- On the support, ‖z‖ ≤ ε * √n
            have h_in_ball := stdMollifierPi_tsupport_subset hε hz
            rw [Metric.mem_closedBall, dist_zero_right] at h_in_ball
            exact mul_le_mul_of_nonneg_right h_in_ball (stdMollifierPi_nonneg ε hε z)
          · -- Outside the support, ρ_ε(z) = 0
            have hz_zero : stdMollifierPi n ε z = 0 := by
              by_contra h
              exact hz (subset_closure (Function.mem_support.mpr h))
            simp only [hz_zero, mul_zero, le_refl]
    _ = (ε * Real.sqrt n) * ∫ z : E n, stdMollifierPi n ε z := by
        rw [MeasureTheory.integral_const_mul]
    _ = ε * Real.sqrt n := by
        rw [stdMollifierPi_integral_eq_one hε, mul_one]
end GaussianSobolev

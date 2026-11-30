-- Prove2me | solution 1 for GaussianSobolev.mollify_dist_le_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:31.185369+00:00
-- url     : https://prove2.me/submissions/1649800b-2e49-4f2c-bd81-14aa2be1b963

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_e3.hex_f5.Thm_GaussianSobolev_mollify_integrand_integrable
import Theorems.hex_60.hex_b2.Thm_GaussianSobolev_mollify_const_integrable
import Theorems.hex_90.hex_3f.Thm_GaussianSobolev_integrable_norm_mul_stdMollifierPi
import Theorems.hex_aa.hex_50.Thm_GaussianSobolev_stdMollifierPi_integral_eq_one
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    dist (mollify ε f x) (f x) ≤ L * ∫ z : E n, ‖z‖ * stdMollifierPi n ε z := by
  -- f_ε(x) - f(x) = ∫ [f(x-z) - f(x)] ρ_ε(z) dz  (using ∫ρ_ε = 1)
  have h_int_one := stdMollifierPi_integral_eq_one (n := n) hε
  rw [dist_eq_norm]
  -- Unfold mollify and work with the explicit integral
  show ‖mollify ε f x - f x‖ ≤ _
  simp only [mollify]
  calc ‖(∫ y, f (x - y) * stdMollifierPi n ε y) - f x‖
      = ‖(∫ z, f (x - z) * stdMollifierPi n ε z) - f x * ∫ z, stdMollifierPi n ε z‖ := by
        rw [h_int_one, mul_one]
    _ = ‖(∫ z, f (x - z) * stdMollifierPi n ε z) - ∫ z, f x * stdMollifierPi n ε z‖ := by
        rw [MeasureTheory.integral_const_mul]
    _ = ‖∫ z, (f (x - z) - f x) * stdMollifierPi n ε z‖ := by
        rw [← integral_sub (mollify_integrand_integrable hf.continuous hε x)
            (mollify_const_integrable hε)]
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        ring
    _ ≤ ∫ z, ‖(f (x - z) - f x) * stdMollifierPi n ε z‖ := norm_integral_le_integral_norm _
    _ = ∫ z, |f (x - z) - f x| * stdMollifierPi n ε z := by
        congr 1; funext z
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdMollifierPi_nonneg ε hε z)]
    _ ≤ ∫ z, (L : ℝ) * (‖z‖ * stdMollifierPi n ε z) := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (stdMollifierPi_nonneg ε hε z)
        · exact Integrable.const_mul (integrable_norm_mul_stdMollifierPi hε) L
        · apply ae_of_all _
          intro z
          have h_lip : dist (f (x - z)) (f x) ≤ L * dist (x - z) x := hf.dist_le_mul (x - z) x
          simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h_lip
          calc |f (x - z) - f x| * stdMollifierPi n ε z
              = dist (f (x - z)) (f x) * stdMollifierPi n ε z := by rw [Real.dist_eq]
            _ ≤ (L : ℝ) * ‖z‖ * stdMollifierPi n ε z := by
                apply mul_le_mul_of_nonneg_right h_lip (stdMollifierPi_nonneg ε hε z)
            _ = (L : ℝ) * (‖z‖ * stdMollifierPi n ε z) := by ring
    _ = (L : ℝ) * ∫ z, ‖z‖ * stdMollifierPi n ε z := by
        rw [MeasureTheory.integral_const_mul]
end GaussianSobolev

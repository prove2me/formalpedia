-- Prove2me | solution 1 for GaussianSobolev.mollify_lipschitzWith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:10.040879+00:00
-- url     : https://prove2.me/submissions/a401009c-18b1-452f-a177-8685028092cb

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_e3.hex_f5.Thm_GaussianSobolev_mollify_integrand_integrable
import Theorems.hex_60.hex_b2.Thm_GaussianSobolev_mollify_const_integrable
import Theorems.hex_aa.hex_50.Thm_GaussianSobolev_stdMollifierPi_integral_eq_one
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hf : LipschitzWith L f) : LipschitzWith L (mollify ε f) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    -- mollify ε f x - mollify ε f y = ∫ [f(x-z) - f(y-z)] ρ_ε(z) dz
    simp only [mollify]
    -- |∫ [f(x-z) - f(y-z)] ρ_ε(z) dz| ≤ ∫ |f(x-z) - f(y-z)| ρ_ε(z) dz
    calc dist (∫ z, f (x - z) * stdMollifierPi n ε z) (∫ z, f (y - z) * stdMollifierPi n ε z)
        = ‖(∫ z, f (x - z) * stdMollifierPi n ε z) - (∫ z, f (y - z) * stdMollifierPi n ε z)‖ := by
          rw [dist_eq_norm]
      _ = ‖∫ z, f (x - z) * stdMollifierPi n ε z - f (y - z) * stdMollifierPi n ε z‖ := by
          rw [integral_sub (mollify_integrand_integrable hf.continuous hε x)
              (mollify_integrand_integrable hf.continuous hε y)]
      _ = ‖∫ z, (f (x - z) - f (y - z)) * stdMollifierPi n ε z‖ := by
          congr 1
          apply integral_congr_ae
          filter_upwards with z
          ring
      _ ≤ ∫ z, ‖(f (x - z) - f (y - z)) * stdMollifierPi n ε z‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ z, |f (x - z) - f (y - z)| * stdMollifierPi n ε z := by
          congr 1; funext z
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdMollifierPi_nonneg ε hε z)]
      _ ≤ ∫ z, (L : ℝ) * dist x y * stdMollifierPi n ε z := by
          apply integral_mono_of_nonneg
          · exact ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (stdMollifierPi_nonneg ε hε z)
          · exact mollify_const_integrable hε
          · apply ae_of_all _
            intro z
            have h_lip : dist (f (x - z)) (f (y - z)) ≤ L * dist (x - z) (y - z) :=
              hf.dist_le_mul (x - z) (y - z)
            have h_eq : dist (x - z) (y - z) = dist x y := by
              simp only [dist_eq_norm]
              congr 1
              abel
            rw [h_eq] at h_lip
            calc |f (x - z) - f (y - z)| * stdMollifierPi n ε z
                = dist (f (x - z)) (f (y - z)) * stdMollifierPi n ε z := by
                  rw [Real.dist_eq]
              _ ≤ (L : ℝ) * dist x y * stdMollifierPi n ε z := by
                  apply mul_le_mul_of_nonneg_right h_lip (stdMollifierPi_nonneg ε hε z)
      _ = (L : ℝ) * dist x y * ∫ z, stdMollifierPi n ε z := by
          rw [MeasureTheory.integral_const_mul]
      _ = (L : ℝ) * dist x y := by
          rw [stdMollifierPi_integral_eq_one hε, mul_one]
end GaussianSobolev

-- Prove2me | solution 1 for GaussianSobolev.tendsto_integral_norm_mul_stdMollifierPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:04.319157+00:00
-- url     : https://prove2.me/submissions/29801564-da5f-46bc-9f68-f01187ed83bf

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Theorems.hex_b3.hex_dd.Thm_GaussianSobolev_integral_norm_mul_stdMollifierPi_le
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution :
    Filter.Tendsto (fun ε => ∫ z : E n, ‖z‖ * stdMollifierPi n ε z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  -- Choose ε₀ such that ε₀ * √n < δ
  use δ / (Real.sqrt n + 1)
  constructor
  · positivity
  · intro ε hε_mem hε_dist
    have hε_pos : 0 < ε := hε_mem
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun z =>
        mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg ε hε_pos z))]
    have hε_small : ε < δ / (Real.sqrt n + 1) := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos] at hε_dist
      exact hε_dist
    have h_sqrt_bound : Real.sqrt n ≤ Real.sqrt n + 1 := by linarith
    calc ∫ z : E n, ‖z‖ * stdMollifierPi n ε z
        ≤ ε * Real.sqrt n := integral_norm_mul_stdMollifierPi_le hε_pos
      _ ≤ ε * (Real.sqrt n + 1) := by
          apply mul_le_mul_of_nonneg_left h_sqrt_bound (le_of_lt hε_pos)
      _ < (δ / (Real.sqrt n + 1)) * (Real.sqrt n + 1) := by
          apply mul_lt_mul_of_pos_right hε_small
          have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
          linarith
      _ = δ := by field_simp
end GaussianSobolev

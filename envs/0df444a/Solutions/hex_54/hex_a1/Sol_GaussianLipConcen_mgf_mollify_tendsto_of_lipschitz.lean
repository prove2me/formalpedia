-- Prove2me | solution 1 for GaussianLipConcen.mgf_mollify_tendsto_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:34.301516+00:00
-- url     : https://prove2.me/submissions/38b70f95-c2e4-424f-8403-6e24e7267ee8

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_2a.hex_f3.Thm_GaussianLipConcen_exp_mollify_tendsto_of_lipschitz
import Theorems.hex_59.hex_82.Thm_GaussianLipConcen_mollify_exp_bound
import Theorems.hex_8d.hex_fa.Thm_GaussianLipConcen_exp_linear_growth_integrable
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_a4.hex_e2.Thm_GaussianSobolev_mollify_smooth_of_lipschitz


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    Tendsto (fun ε => ∫ x, exp (t * mollify ε f x) ∂(stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, exp (t * f x) ∂(stdGaussianE n))) := by
  let bound : 𝔼 → ℝ := fun x => exp (|t| * (|f 0| + L * Real.sqrt n + L * ‖x‖))
  apply tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h_smooth := mollify_smooth_of_lipschitz hf hε
    exact (continuous_exp.comp (continuous_const.mul h_smooth.continuous)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le]
    have h := mollify_exp_bound hε.1 (le_of_lt hε.2) hf t x
    calc exp (t * mollify ε f x) ≤ exp (|t * mollify ε f x|) := exp_le_exp_of_le (le_abs_self _)
      _ ≤ exp (|t| * (|f 0| + L * Real.sqrt n + L * ‖x‖)) := exp_le_exp.mpr h
  · exact exp_linear_growth_integrable t
  · filter_upwards with x
    exact exp_mollify_tendsto_of_lipschitz hf t x
end GaussianLipConcen

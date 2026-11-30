-- Prove2me | solution 1 for GaussianLipConcen.integral_mollify_tendsto_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:32.150633+00:00
-- url     : https://prove2.me/submissions/d2fa83b9-83a5-459e-b7cc-dfcda3e00891

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_0f.hex_68.Thm_GaussianLipConcen_mollify_linear_growth
import Theorems.hex_c5.hex_30.Thm_GaussianLipConcen_linear_growth_integrable
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_a4.hex_e2.Thm_GaussianSobolev_mollify_smooth_of_lipschitz
import Theorems.hex_42.hex_71.Thm_GaussianSobolev_mollify_tendsto_of_lipschitz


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
    (hf : LipschitzWith L f) :
    Tendsto (fun ε => ∫ x, mollify ε f x ∂(stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, f x ∂(stdGaussianE n))) := by
  let bound : 𝔼 → ℝ := fun x => |f 0| + L * Real.sqrt n + L * ‖x‖
  apply tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h_smooth := mollify_smooth_of_lipschitz hf hε
    exact h_smooth.continuous.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact mollify_linear_growth hε.1 (le_of_lt hε.2) hf x
  · exact linear_growth_integrable
  · filter_upwards with x
    exact mollify_tendsto_of_lipschitz hf x
end GaussianLipConcen

-- Prove2me | solution 1 for GaussianLipConcen.mollify_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:28.666925+00:00
-- url     : https://prove2.me/submissions/98b1c1df-1a00-4b61-ad4f-873b6e3ada07

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_0f.hex_68.Thm_GaussianLipConcen_mollify_linear_growth

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : LipschitzWith L f) (t : ℝ) (x : 𝔼) :
    |t * mollify ε f x| ≤ |t| * (|f 0| + L * Real.sqrt n + L * ‖x‖) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  exact mollify_linear_growth hε hε1 hf x
end GaussianLipConcen

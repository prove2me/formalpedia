-- Prove2me | solution 1 for LeastSquares.convex_comb_mem_l1PredictorClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:22.731215+00:00
-- url     : https://prove2.me/submissions/8e546432-8711-472a-8314-ee28bacb6400

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Theorems.hex_13.hex_3f.Thm_LeastSquares_l1norm_smul
import Theorems.hex_21.hex_6d.Thm_LeastSquares_l1norm_add_le
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} {t : ℝ}
    (hf : f ∈ l1PredictorClass d R) (hg : g ∈ l1PredictorClass d R)
    (ht_pos : 0 ≤ t) (ht_le : t ≤ 1) :
    t • f + (1 - t) • g ∈ l1PredictorClass d R := by
  obtain ⟨θ₁, hθ₁_norm, hθ₁_eq⟩ := hf
  obtain ⟨θ₂, hθ₂_norm, hθ₂_eq⟩ := hg
  use t • θ₁ + (1 - t) • θ₂
  have h1mt_pos : 0 ≤ 1 - t := by linarith
  constructor
  · -- ‖t • θ₁ + (1-t) • θ₂‖₁ ≤ R
    calc l1norm (t • θ₁ + (1 - t) • θ₂)
        ≤ l1norm (t • θ₁) + l1norm ((1 - t) • θ₂) := l1norm_add_le _ _
      _ = |t| * l1norm θ₁ + |1 - t| * l1norm θ₂ := by rw [l1norm_smul, l1norm_smul]
      _ = t * l1norm θ₁ + (1 - t) * l1norm θ₂ := by
          rw [abs_of_nonneg ht_pos, abs_of_nonneg h1mt_pos]
      _ ≤ t * R + (1 - t) * R := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hθ₁_norm ht_pos
          · exact mul_le_mul_of_nonneg_left hθ₂_norm h1mt_pos
      _ = R := by ring
  · ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ₁_eq, hθ₂_eq,
               inner_add_left, inner_smul_left, RCLike.conj_to_real]
end LeastSquares

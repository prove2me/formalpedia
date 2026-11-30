-- Prove2me | solution 1 for RMT.fixed_vector_matrix_apply_sq_sub_scaled_dim_tail_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:33.954494+00:00
-- url     : https://prove2.me/submissions/8a40f764-93e3-45c1-b50f-8f4848bfe3f6

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_a8.hex_1a.Thm_RMT_fixed_unit_vector_matrix_apply_sq_sub_dim_tail_hdp
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K u : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hu : 0 < u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    (μ {ω |
      u ≤ |‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2|}).toReal ≤
      2 * exp (-(1 / (4 * hdpHansonWrightConstant)) *
        min (u ^ 2 / (K ^ 4 * (m : ℝ))) (u / K ^ 2)) := by
  by_cases hx0 : x = 0
  · have hset :
        {ω : Ω |
          u ≤ |‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2|} =
          ∅ := by
      ext ω
      simp [hx0, not_le_of_gt hu]
    rw [hset, measure_empty, ENNReal.toReal_zero]
    positivity
  · let r : ℝ := ‖x‖
    let y : EuclideanSpace ℝ (Fin n) := r⁻¹ • x
    have hr_pos : 0 < r := by
      dsimp [r]
      exact norm_pos_iff.mpr hx0
    have hy : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hx_eq : x = r • y := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hr_sq_le_one : r ^ 2 ≤ 1 := by
      dsimp [r]
      nlinarith [norm_nonneg x, hx]
    have hsubset :
        {ω |
          u ≤ |‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2|} ⊆
          {ω | u ≤ |‖(randomMatrix A ω).toEuclideanLin y‖ ^ 2 - (m : ℝ)|} := by
      intro ω hω
      let T := (randomMatrix A ω).toEuclideanLin
      have hTx : T x = r • T y := by
        rw [hx_eq, map_smul]
      have hdiff :
          ‖T x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2 =
            r ^ 2 * (‖T y‖ ^ 2 - (m : ℝ)) := by
        rw [hTx]
        have hrnorm : ‖(r : ℝ)‖ = r := Real.norm_of_nonneg hr_pos.le
        rw [norm_smul, hrnorm]
        change (r * ‖T y‖) ^ 2 - (m : ℝ) * r ^ 2 =
          r ^ 2 * (‖T y‖ ^ 2 - (m : ℝ))
        ring
      have hdiff_abs :
          |‖T x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2| =
            r ^ 2 * |‖T y‖ ^ 2 - (m : ℝ)| := by
        rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc
        u ≤ |‖T x‖ ^ 2 - (m : ℝ) * ‖x‖ ^ 2| := hω
        _ = r ^ 2 * |‖T y‖ ^ 2 - (m : ℝ)| := hdiff_abs
        _ ≤ |‖T y‖ ^ 2 - (m : ℝ)| := by
          calc
            r ^ 2 * |‖T y‖ ^ 2 - (m : ℝ)|
                ≤ 1 * |‖T y‖ ^ 2 - (m : ℝ)| :=
                  mul_le_mul_of_nonneg_right hr_sq_le_one (abs_nonneg _)
            _ = |‖T y‖ ^ 2 - (m : ℝ)| := one_mul _
    have htail :=
      fixed_unit_vector_matrix_apply_sq_sub_dim_tail_hdp
        (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def hK hu.le hy
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)).trans htail
end RMT

-- Prove2me | solution 1 for RMT.fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:23.002847+00:00
-- url     : https://prove2.me/submissions/3e872429-c4ff-4d7e-8e00-c325f3df0c73

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_8d.hex_60.Thm_RMT_row_inner_hasSubgaussianMGF_of_max_row_psi2
import Theorems.hex_c0.hex_69.Thm_RMT_randomVector_norm_sq_eq_sum_sq
import Theorems.hex_a6.hex_44.Thm_RMT_randomVector_rowProjection_eq_toEuclideanLin
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul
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
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    {x : EuclideanSpace ℝ (Fin n)} :
    Integrable
      (fun ω => (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2) μ := by
  by_cases hx0 : x = 0
  · convert integrable_const (μ := μ) (c := (0 : ℝ)) using 1
    funext ω
    simp [hx0]
  · let r : ℝ := ‖x‖
    let y : EuclideanSpace ℝ (Fin n) := r⁻¹ • x
    let a : ℝ := r ^ 2 / (m : ℝ)
    have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
    have hr_pos : 0 < r := by
      dsimp [r]
      exact norm_pos_iff.mpr hx0
    have hr_nonneg : 0 ≤ r := hr_pos.le
    have hy : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hx_eq : x = r • y := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    let X : Fin m → Ω → ℝ :=
      fun i => fun ω => inner ℝ (randomMatrixRowVector A i ω) y
    have hX_subG :
        ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ := by
      intro i
      dsimp [X]
      exact row_inner_hasSubgaussianMGF_of_max_row_psi2
        (A := A) (μ := μ) hK_def hA.finite_row_psi2 i hy
    have hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := by
      intro i
      exact integrable_pow_of_integrable_exp_mul
        (X := X i) (t := 1) one_ne_zero
        (by simpa using (hX_subG i).integrable_exp_mul 1)
        (by simpa using (hX_subG i).integrable_exp_mul (-1)) 2
    have hunit_int :
        Integrable (fun ω => ‖(randomMatrix A ω).toEuclideanLin y‖ ^ 2 - (m : ℝ)) μ := by
      have hsum_int : Integrable (fun ω => ∑ i, X i ω ^ 2) μ :=
        integrable_finsetSum _ fun i _ => hX_sq_int i
      refine (hsum_int.sub (integrable_const (c := (m : ℝ)))).congr ?_
      filter_upwards with ω
      rw [show (randomMatrix A ω).toEuclideanLin y = HansonWright.randomVector X ω by
        dsimp [X]
        exact (randomVector_rowProjection_eq_toEuclideanLin A ω y).symm]
      rw [randomVector_norm_sq_eq_sum_sq]
      rfl
    have hscaled_eq : ∀ ω,
        (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 =
          a * (‖(randomMatrix A ω).toEuclideanLin y‖ ^ 2 - (m : ℝ)) := by
      intro ω
      let T := (randomMatrix A ω).toEuclideanLin
      have hTx : T x = r • T y := by
        rw [hx_eq, map_smul]
      have hrnorm : ‖(r : ℝ)‖ = r := Real.norm_of_nonneg hr_nonneg
      dsimp [a]
      rw [hTx, norm_smul, hrnorm]
      change (m : ℝ)⁻¹ * (r * ‖T y‖) ^ 2 - r ^ 2 =
        r ^ 2 / (m : ℝ) * (‖T y‖ ^ 2 - (m : ℝ))
      field_simp [hmR_pos.ne']
    refine (hunit_int.const_mul a).congr ?_
    filter_upwards with ω
    exact (hscaled_eq ω).symm
end RMT

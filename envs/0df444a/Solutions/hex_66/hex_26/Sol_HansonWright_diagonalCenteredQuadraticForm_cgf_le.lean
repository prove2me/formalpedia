-- Prove2me | solution 1 for HansonWright.diagonalCenteredQuadraticForm_cgf_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:02.033727+00:00
-- url     : https://prove2.me/submissions/168b836c-60d6-4710-b681-f31366a0994d

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_08.hex_f4.Thm_HansonWright_operatorNorm_nonneg
import Theorems.hex_e5.hex_1d.Thm_HansonWright_sum_diag_sq_le_frobeniusNorm_sq
import Theorems.hex_b3.hex_1a.Thm_HansonWright_abs_diag_le_operatorNorm
import Theorems.hex_7e.hex_39.Thm_HansonWright_integrable_exp_centered_sq_of_hasSubgaussianMGF_of_le
import Theorems.hex_3e.hex_5d.Thm_HansonWright_centered_sq_cgf_le_of_hasSubgaussianMGF_of_le
import Theorems.hex_aa.hex_65.Thm_HansonWright_cgf_const_mul
import Theorems.hex_60.hex_3d.Thm_HansonWright_iIndepFun_centered_sq
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K C θ : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hC_domain : exp 1 ≤ C) (hC_quad : 2 * exp 1 ^ 3 ≤ C)
    (hOp : 0 < operatorNorm A)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hθ : |θ| ≤ (2 * C * K ^ 2 * operatorNorm A)⁻¹) :
    cgf (diagonalCenteredQuadraticForm μ A X) μ θ ≤
      C * θ ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by
  let Y : Fin n → Ω → ℝ :=
    fun i ω => X i ω ^ 2 - ∫ ω, X i ω ^ 2 ∂μ
  let Z : Fin n → Ω → ℝ := fun i ω => A i i * Y i ω
  have hKsq_pos : 0 < K ^ 2 := sq_pos_of_pos hK
  have hKsq_nonneg : 0 ≤ K ^ 2 := hKsq_pos.le
  have hC0_le : ((⟨K ^ 2, sq_nonneg K⟩ : ℝ≥0) : ℝ) ≤ K ^ 2 := by simp
  have hscale :
      |θ| * K ^ 2 * operatorNorm A ≤ 1 / (2 * C) := by
    have hfactor_nonneg : 0 ≤ K ^ 2 * operatorNorm A :=
      mul_nonneg hKsq_nonneg (operatorNorm_nonneg A)
    calc
      |θ| * K ^ 2 * operatorNorm A
          = |θ| * (K ^ 2 * operatorNorm A) := by ring_nf
      _ ≤ (2 * C * K ^ 2 * operatorNorm A)⁻¹ * (K ^ 2 * operatorNorm A) :=
          mul_le_mul_of_nonneg_right hθ hfactor_nonneg
      _ = 1 / (2 * C) := by
          field_simp [hC.ne', hKsq_pos.ne', hOp.ne']
  have hhalf_i : ∀ i, |A i i * θ| * K ^ 2 * exp 1 ≤ 1 / 2 := by
    intro i
    have hdiag := abs_diag_le_operatorNorm A i
    have hθ_abs_nonneg : 0 ≤ |θ| := abs_nonneg θ
    have hle_op :
        |θ| * |A i i| * K ^ 2 ≤ |θ| * operatorNorm A * K ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiag hθ_abs_nonneg) hKsq_nonneg
    calc
      |A i i * θ| * K ^ 2 * exp 1
          = (|θ| * |A i i| * K ^ 2) * exp 1 := by
              rw [abs_mul]
              ring_nf
      _ ≤ (|θ| * operatorNorm A * K ^ 2) * exp 1 :=
          mul_le_mul_of_nonneg_right hle_op (exp_nonneg 1)
      _ = (|θ| * K ^ 2 * operatorNorm A) * exp 1 := by ring_nf
      _ ≤ (1 / (2 * C)) * exp 1 :=
          mul_le_mul_of_nonneg_right hscale (exp_nonneg 1)
      _ ≤ 1 / 2 := by
          have hdiv : exp 1 / C ≤ 1 := (div_le_one hC).mpr hC_domain
          calc
            (1 / (2 * C)) * exp 1 = (1 / 2) * (exp 1 / C) := by
              field_simp [hC.ne']
            _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by norm_num)
            _ = 1 / 2 := by norm_num
  have hZ_indep : iIndepFun Z μ := by
    have hY_indep : iIndepFun Y μ := by
      simpa [Y] using iIndepFun_centered_sq (μ := μ) (X := X) h_indep
    simpa [Z, Function.comp_def] using
      hY_indep.comp (fun i x => A i i * x) (fun _ => by fun_prop)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := by
    intro i
    dsimp [Z, Y]
    exact (((hX_subG i).aemeasurable.pow_const 2).sub_const _).const_mul _
  have hZ_int :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω => exp (θ * Z i ω)) μ := by
    intro i _
    have hsmall_lt : |A i i * θ| * K ^ 2 * exp 1 < 1 := by
      linarith [hhalf_i i]
    have hint :=
      integrable_exp_centered_sq_of_hasSubgaussianMGF_of_le
        (hX_subG i) hKsq_pos hC0_le hsmall_lt
    convert hint using 1
    ext ω
    dsimp [Z, Y]
    ring_nf
  have hcgf_sum :
      cgf (fun ω => ∑ i, Z i ω) μ θ = ∑ i, cgf (Z i) μ θ := by
    have hfun : (fun ω => ∑ i, Z i ω) = (∑ i, Z i) := by
      ext ω
      simp
    rw [hfun]
    exact hZ_indep.cgf_sum₀ hZ_meas (s := Finset.univ) hZ_int
  have hcgf_i :
      ∀ i, cgf (Z i) μ θ ≤
        2 * exp 1 * (A i i * θ * K ^ 2 * exp 1) ^ 2 := by
    intro i
    have hbase :=
      centered_sq_cgf_le_of_hasSubgaussianMGF_of_le
        (hX_subG i) hKsq_pos hC0_le (hhalf_i i)
    calc
      cgf (Z i) μ θ
          = cgf (Y i) μ (A i i * θ) := by
              dsimp [Z]
              exact cgf_const_mul (μ := μ) (Y := Y i) (A i i) θ
      _ ≤ 2 * exp 1 * (A i i * θ * K ^ 2 * exp 1) ^ 2 := hbase
  have hsum_cgf_le :
      (∑ i, cgf (Z i) μ θ) ≤
        ∑ i, 2 * exp 1 * (A i i * θ * K ^ 2 * exp 1) ^ 2 :=
    Finset.sum_le_sum fun i _ => hcgf_i i
  have hsum_eq :
      (∑ i, 2 * exp 1 * (A i i * θ * K ^ 2 * exp 1) ^ 2) =
        (2 * exp 1 ^ 3) * θ ^ 2 * K ^ 4 * ∑ i, A i i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
  have hconst_le :
      (2 * exp 1 ^ 3) * θ ^ 2 * K ^ 4 * ∑ i, A i i ^ 2 ≤
        C * θ ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by
    have hnonneg : 0 ≤ θ ^ 2 * K ^ 4 := by positivity
    have hdiag_le := sum_diag_sq_le_frobeniusNorm_sq A
    calc
      (2 * exp 1 ^ 3) * θ ^ 2 * K ^ 4 * ∑ i, A i i ^ 2
          = (2 * exp 1 ^ 3) * (θ ^ 2 * K ^ 4) * ∑ i, A i i ^ 2 := by ring_nf
      _ ≤ C * (θ ^ 2 * K ^ 4) * ∑ i, A i i ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_quad hnonneg)
            (Finset.sum_nonneg fun i _ => sq_nonneg (A i i))
      _ ≤ C * (θ ^ 2 * K ^ 4) * frobeniusNorm A ^ 2 := by
          exact mul_le_mul_of_nonneg_left hdiag_le
            (mul_nonneg hC.le hnonneg)
      _ = C * θ ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by ring_nf
  calc
    cgf (diagonalCenteredQuadraticForm μ A X) μ θ
        = cgf (fun ω => ∑ i, Z i ω) μ θ := by rfl
    _ = ∑ i, cgf (Z i) μ θ := hcgf_sum
    _ ≤ ∑ i, 2 * exp 1 * (A i i * θ * K ^ 2 * exp 1) ^ 2 := hsum_cgf_le
    _ = (2 * exp 1 ^ 3) * θ ^ 2 * K ^ 4 * ∑ i, A i i ^ 2 := hsum_eq
    _ ≤ C * θ ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := hconst_le
end HansonWright

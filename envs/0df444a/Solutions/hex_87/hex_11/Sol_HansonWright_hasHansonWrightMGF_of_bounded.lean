-- Prove2me | solution 1 for HansonWright.hasHansonWrightMGF_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:44.364657+00:00
-- url     : https://prove2.me/submissions/632f6cf7-7d16-42ef-8cac-e4424caa14b2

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
import Theorems.hex_52.hex_c2.Thm_HansonWright_entrywiseL1Norm_nonneg
import Theorems.hex_19.hex_dd.Thm_HansonWright_randomQuadraticForm_aemeasurable
import Theorems.hex_d3.hex_3f.Thm_HansonWright_randomQuadraticForm_mem_Icc_of_ae_coord_bound
import Theorems.hex_45.hex_aa.Thm_HansonWright_bounded_hansonWright_cgf_constant_le
import Theorems.hex_bc.hex_6d.Thm_HansonWright_hasSubgaussianMGF_of_abs_le_of_integral_eq_zero
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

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
    {K C : ℝ} (hK : 0 ≤ K) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_bound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ K)
    (hC_bound : 2 * entrywiseL1Norm A ^ 2 ≤ C * frobeniusNorm A ^ 2) :
    HasHansonWrightMGF μ A X K C := by
  set B : ℝ := K ^ 2 * entrywiseL1Norm A with hB_def
  have hB_nonneg : 0 ≤ B := by
    rw [hB_def]
    exact mul_nonneg (sq_nonneg K) (entrywiseL1Norm_nonneg A)
  have hZ_meas : AEMeasurable (randomQuadraticForm A X) μ :=
    randomQuadraticForm_aemeasurable A hX_meas
  have hZ_range :
      ∀ᵐ ω ∂μ, randomQuadraticForm A X ω ∈ Set.Icc (-B) B := by
    simpa [B, hB_def] using
      randomQuadraticForm_mem_Icc_of_ae_coord_bound (μ := μ) A hK hX_bound
  have hZ_int : Integrable (randomQuadraticForm A X) μ :=
    Integrable.of_mem_Icc (-B) B hZ_meas hZ_range
  have hmean_abs : |∫ ω, randomQuadraticForm A X ω ∂μ| ≤ B := by
    have hlower :
        -B ≤ ∫ ω, randomQuadraticForm A X ω ∂μ := by
      calc -B = ∫ _ω, (-B : ℝ) ∂μ := by simp
        _ ≤ ∫ ω, randomQuadraticForm A X ω ∂μ := by
            exact integral_mono_ae (integrable_const _) hZ_int
              (hZ_range.mono fun _ hω => hω.1)
    have hupper :
        ∫ ω, randomQuadraticForm A X ω ∂μ ≤ B := by
      calc ∫ ω, randomQuadraticForm A X ω ∂μ
          ≤ ∫ _ω, (B : ℝ) ∂μ := by
            exact integral_mono_ae hZ_int (integrable_const _)
              (hZ_range.mono fun _ hω => hω.2)
        _ = B := by simp
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hY_meas : AEMeasurable (centeredQuadraticForm μ A X) μ :=
    hZ_meas.sub_const _
  have hY_bound :
      ∀ᵐ ω ∂μ, |centeredQuadraticForm μ A X ω| ≤ 2 * B := by
    filter_upwards [hZ_range] with ω hω
    have hZ_abs : |randomQuadraticForm A X ω| ≤ B := abs_le.mpr hω
    unfold centeredQuadraticForm
    calc |randomQuadraticForm A X ω - ∫ x, randomQuadraticForm A X x ∂μ|
        ≤ |randomQuadraticForm A X ω| + |∫ x, randomQuadraticForm A X x ∂μ| :=
          abs_sub _ _
      _ ≤ B + B := add_le_add hZ_abs hmean_abs
      _ = 2 * B := by ring
  have hY_center : ∫ ω, centeredQuadraticForm μ A X ω ∂μ = 0 := by
    unfold centeredQuadraticForm
    rw [integral_sub hZ_int (integrable_const _)]
    simp
  have h_sg :
      HasSubgaussianMGF (centeredQuadraticForm μ A X)
        ⟨(2 * B) ^ 2, sq_nonneg (2 * B)⟩ μ :=
    hasSubgaussianMGF_of_abs_le_of_integral_eq_zero hY_meas (by positivity)
      hY_bound hY_center
  refine ⟨?_, fun l _ => h_sg.integrable_exp_mul l⟩
  intro l _
  have h_cgf := h_sg.cgf_le l
  have h_const :
      ((⟨(2 * B) ^ 2, sq_nonneg (2 * B)⟩ : ℝ≥0) : ℝ) * l ^ 2 / 2 =
        2 * B ^ 2 * l ^ 2 := by
    simp
    ring
  calc cgf (centeredQuadraticForm μ A X) μ l
      ≤ ((⟨(2 * B) ^ 2, sq_nonneg (2 * B)⟩ : ℝ≥0) : ℝ) * l ^ 2 / 2 := h_cgf
    _ = 2 * B ^ 2 * l ^ 2 := h_const
    _ ≤ C * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by
        rw [hB_def]
        exact bounded_hansonWright_cgf_constant_le A hC_bound l
end HansonWright

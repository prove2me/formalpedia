-- Prove2me | solution 1 for Loeffen2008.Bridges.bvWeightedResidualNoStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:37:43.342671+00:00
-- url     : https://prove2.me/submissions/ba30f352-a31b-42ea-8a13-1d460744c245

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_1c.hex_76.Thm_AvramDividend_Classical_scaleFunction_monotone
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Theorems.hex_a6.hex_80.Thm_AvramDividend_Classical_bv_signed_generator_kernel_product_integrable
import Theorems.hex_ed.hex_c1.Thm_AvramDividend_Classical_bv_weighted_jump_integrable_of_product_integrable
import Theorems.hex_5f.hex_43.Thm_AvramDividend_Classical_bv_scale_weighted_deriv_transform_of_boundary
import Theorems.hex_5a.hex_46.Thm_AvramDividend_Classical_bv_exponential_jump_integrable_nonneg
import Theorems.hex_f5.hex_00.Thm_AvramDividend_Classical_bv_truncated_negative_jump_integrable
import Theorems.hex_86.hex_24.Thm_AvramDividend_Classical_bv_truncated_jump_integral_eq_characteristic_drift_difference
import Theorems.hex_48.hex_63.Thm_AvramDividend_Classical_bv_weighted_jump_transform_from_fixed_jump_fubini
import Theorems.hex_62.hex_ea.Thm_AvramDividend_Classical_bv_weighted_generator_residual_integral_decomposition
import Theorems.hex_12.hex_ec.Thm_AvramDividend_Classical_bv_weighted_residual_integrable_from_scale
import Theorems.hex_dd.hex_f1.Thm_AvramDividend_Classical_bv_laplace_exponent_rearrangement_of_integrable

set_option autoImplicit false

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

/-- Assemble the entire BV q-scale generator residual transform. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hbv : X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hC1 : ContDiffOn ℝ 1 W (Ioi 0)) (hOrigin : X.drift * W 0 = 1) :
    ∀ θ : ℝ, 0 ≤ θ → q < X.ψ θ →
      IntegrableOn (fun x : ℝ =>
        Real.exp (-(θ * x)) * (X.generator W x - q * W x))
        (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ),
        Real.exp (-(θ * x)) * (X.generator W x - q * W x)) = 0 := by
  intro θ hθ hqθ
  have hMon := scaleFunction_monotone X q W hW
  have hWint := (hW.2.2.2.2 θ hθ hqθ).1
  have hWlap := (hW.2.2.2.2 θ hθ hqθ).2
  have hDint :=
    chat07_scale_weighted_deriv_integrable_positive_halfline X q W hW θ hθ hqθ
  have hProd :=
    bv_signed_generator_kernel_product_integrable X hbv q W hW hMon θ hθ hqθ
  have hJint := bv_weighted_jump_integrable_of_product_integrable X θ W hProd
  have hCont : ContinuousWithinAt W (Ici (0 : ℝ)) 0 :=
    hW.2.2.1.continuousWithinAt (by simp)
  have hDer : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt W (deriv W x) x := by
    intro x hx
    exact ((hC1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt
  have hD :=
    bv_scale_weighted_deriv_transform_of_boundary
      X q W hW θ hθ hqθ hCont hDer hWint hWlap
  have hExp := bv_exponential_jump_integrable_nonneg X hbv θ hθ
  have hK := bv_truncated_negative_jump_integrable X hbv
  have hKval := bv_truncated_jump_integral_eq_characteristic_drift_difference X hbv
  have hComp : IntegrableOn
      (fun y : ℝ => θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y)
      (Iio (0 : ℝ)) X.ν := by
    change Integrable
      (fun y : ℝ => θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y)
      (X.ν.restrict (Iio 0))
    convert hK.integrable.const_mul θ using 1
    funext y
    simp [mul_assoc]
    left
    left
    rfl
  have hJ :=
    bv_weighted_jump_transform_from_fixed_jump_fubini
      X q W hW θ hθ hqθ hCont hDer hDint hProd hExp hK hKval
  have hRdecomp :=
    bv_weighted_generator_residual_integral_decomposition
      X hbv q θ W hDint hJint hWint hWlap
  have hRint :=
    bv_weighted_residual_integrable_from_scale
      X hbv q W hW hMon θ hθ hqθ hWint
  refine ⟨hRint, ?_⟩
  have hPsi := bv_laplace_exponent_rearrangement_of_integrable X hbv θ hExp hComp
  have heq : X.drift*θ + (∫ y in Iio (0:ℝ), Real.exp (θ*y)-1 ∂X.ν)-q = X.ψ θ-q := by
    rw [hPsi]
  rw [hRdecomp,hD,hJ]
  calc
    _ = (X.drift*θ + (∫ y in Iio (0:ℝ), Real.exp (θ*y)-1 ∂X.ν)-q) *
        (X.ψ θ-q)⁻¹-X.drift*W 0 := by ring
    _ = (X.ψ θ-q)*(X.ψ θ-q)⁻¹-X.drift*W 0 := by rw [heq]
    _ = 0 := by
      rw [mul_inv_cancel₀ (sub_pos.mpr hqθ).ne',hOrigin,sub_self]

-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_ad_insertion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:27.205509+00:00
-- url     : https://prove2.me/submissions/4f5139c6-545b-428a-ad72-c79afb04b742

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_49.hex_29.Thm_UnitaryProducts_norm_I_smul_adL_le
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (A D : 𝕄) {n k : ℕ} (hk : k < n) {ν : ℝ} (hν : 0 ≤ ν) :
    ‖(ν : ℂ) • ((adL Ω ^ k) (adL A ((adL Ω ^ (n - 1 - k)) D)))‖ ≤
      2 * ν * w ^ (n - 1) * ‖A‖ * ‖D‖ := by
  have hp (m : ℕ) (X : 𝕄) : ‖(adL Ω ^ m) X‖ ≤ w ^ m * ‖X‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ad_power_norm_le hΩ hwidth m) (norm_nonneg _))
  have ha : ‖adL A‖ ≤ 2 * ‖A‖ := by
    have h := norm_I_smul_adL_le A 0
    simpa only [norm_smul, Complex.norm_I, one_mul, zero_smul, sub_zero] using h
  have hmiddle (X : 𝕄) : ‖adL A X‖ ≤ 2 * ‖A‖ * ‖X‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν]
  calc
    _ ≤ ν * (w ^ k * (2 * ‖A‖ * (w ^ (n - 1 - k) * ‖D‖))) := by
      gcongr
      exact (hp k _).trans (mul_le_mul_of_nonneg_left
        ((hmiddle _).trans (mul_le_mul_of_nonneg_left (hp (n - 1 - k) D)
          (by positivity))) (pow_nonneg hw0 _))
    _ = 2 * ν * (w ^ k * w ^ (n - 1 - k)) * ‖A‖ * ‖D‖ := by ring
    _ = _ := by rw [← pow_add, show k + (n - 1 - k) = n - 1 by omega]
end UnitaryProducts.PaperProof

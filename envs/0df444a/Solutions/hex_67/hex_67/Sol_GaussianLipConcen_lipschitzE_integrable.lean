-- Prove2me | solution 1 for GaussianLipConcen.lipschitzE_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:54:27.505364+00:00
-- url     : https://prove2.me/submissions/875b0c82-8809-41d7-a72e-d747dfad50b2

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_29.hex_f0.Thm_LipschitzConcentration_lipschitz_integrable_stdGaussianPi
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
namespace GaussianLipConcen
theorem _root_.solution {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f) :
    Integrable f (stdGaussianE n) := by
  unfold stdGaussianE
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have h_eq : Measure.map (⇑(EuclideanSpace.equiv (Fin n) ℝ).symm) (stdGaussianPi n) =
              Measure.map e (stdGaussianPi n) := rfl
  rw [h_eq, integrable_map_equiv e]
  let f' := f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hf'_lip : LipschitzWith (Real.toNNReal (Real.sqrt n * L)) f' := by
    have he_lip : LipschitzWith (Real.toNNReal (Real.sqrt n)) (EuclideanSpace.equiv (Fin n) ℝ).symm := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro w₁ w₂
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg n)]
      have h_norm : ∀ v : Fin n → ℝ, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ≤ Real.sqrt n * ‖v‖ := by
        intro v
        rw [EuclideanSpace.norm_eq]
        have h_sum : ∑ i, ‖v i‖^2 ≤ n * ‖v‖^2 := by
          have h_each : ∀ i, ‖v i‖^2 ≤ ‖v‖^2 := fun i => by
            have := norm_le_pi_norm v i
            exact sq_le_sq' (by linarith [norm_nonneg (v i)]) this
          calc ∑ i, ‖v i‖^2 ≤ ∑ _ : Fin n, ‖v‖^2 := sum_le_sum (fun i _ => h_each i)
            _ = n * ‖v‖^2 := by simp
        calc Real.sqrt (∑ i, ‖v i‖^2)
            ≤ Real.sqrt (n * ‖v‖^2) := Real.sqrt_le_sqrt h_sum
          _ = Real.sqrt n * Real.sqrt (‖v‖^2) := Real.sqrt_mul (Nat.cast_nonneg n) _
          _ = Real.sqrt n * |‖v‖| := by rw [Real.sqrt_sq_eq_abs]
          _ = Real.sqrt n * ‖v‖ := by rw [abs_of_nonneg (norm_nonneg _)]
      calc dist ((EuclideanSpace.equiv (Fin n) ℝ).symm w₁) ((EuclideanSpace.equiv (Fin n) ℝ).symm w₂)
          = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w₁ - (EuclideanSpace.equiv (Fin n) ℝ).symm w₂‖ := dist_eq_norm _ _
        _ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (w₁ - w₂)‖ := by simp [map_sub]
        _ ≤ Real.sqrt n * ‖w₁ - w₂‖ := h_norm _
        _ = Real.sqrt n * dist w₁ w₂ := by rw [dist_eq_norm]
    have h := hf_lip.comp he_lip
    convert h using 2
    rw [mul_comm, Real.toNNReal_mul hL]
  exact LipschitzConcentration.lipschitz_integrable_stdGaussianPi f'
    (Real.sqrt n * L) (by positivity) hf'_lip
end GaussianLipConcen

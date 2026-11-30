-- Prove2me | solution 1 for LogSobolev.entropy_duality_T
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:28.51553+00:00
-- url     : https://prove2.me/submissions/dcbaaf44-9a25-4dc7-9bae-10a03de48aaa

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_28.hex_b5.Thm_LogSobolev_integralYLogT_of_pos_on_Y
import Theorems.hex_56.hex_6b.Thm_LogSobolev_integralYLogT_eq_bot
import Theorems.hex_c4.hex_41.Thm_LogSobolev_entropy_mem_dualEntropySetT
import Theorems.hex_bc.hex_ef.Thm_LogSobolev_dualEntropySetT_le_entropy
import Theorems.hex_08.hex_72.Thm_LogSobolev_dualEntropySetT_nonempty
import Theorems.hex_72.hex_74.Thm_LogSobolev_dualEntropySetT_bddAbove
import Theorems.hex_ca.hex_20.Thm_LogSobolev_entropy_eq_zero_of_mean_zero

attribute [local simp] LogSobolev.logExtendedReal_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    (entropy μ Y : EReal) = sSup (dualEntropySetT μ Y) := by
  by_cases hY_mean : ∫ ω, Y ω ∂μ = 0
  · -- Case E[Y] = 0: Y = 0 a.e., entropy = 0
    have hY_zero : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hY_nn hY_int).mp hY_mean
    have h_ent_zero : entropy μ Y = 0 := entropy_eq_zero_of_mean_zero Y hY_nn hY_int hY_mean
    rw [h_ent_zero]
    simp only [EReal.coe_zero]
    apply le_antisymm
    · -- 0 ≤ sSup: show 0 is in the set
      apply le_csSup
      · -- Bounded above by 0
        use 0
        intro x hx
        obtain ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, hx_eq⟩ := hx
        by_cases hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω
        · rw [integralYLogT_of_pos_on_Y Y T hT_pos_on_Y] at hx_eq
          rw [hx_eq]
          -- When Y = 0 a.e., the integral is 0
          have h_int_zero : ∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ = 0 := by
            have h_ae : (fun ω => Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ))) =ᵐ[μ]
                        (fun _ => (0 : ℝ)) := by
              filter_upwards [hY_zero] with ω hω
              simp [hω]
            rw [integral_congr_ae h_ae, integral_const, smul_zero]
          simp [h_int_zero]
        · rw [integralYLogT_eq_bot Y T hT_pos_on_Y] at hx_eq
          rw [hx_eq]
          exact bot_le
      · -- 0 is in the set (take T = 1)
        refine ⟨fun _ => 1, measurable_const, Eventually.of_forall (fun _ => zero_le_one),
                integrable_const 1, ?_, ?_⟩
        · simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, zero_lt_one]
        · have h1_int : ∫ ω, (1 : ℝ) ∂μ = 1 := by simp [integral_const, probReal_univ]
          have h1_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < (1 : ℝ) := Eventually.of_forall (fun _ _ => one_pos)
          rw [integralYLogT_of_pos_on_Y Y (fun _ => 1) h1_pos_on_Y]
          simp only [Real.log_one, h1_int, sub_self, mul_zero, integral_const, smul_zero]
          rfl
    · -- sSup ≤ 0: all elements ≤ 0
      apply csSup_le
      · -- Nonempty
        refine ⟨0, ?_⟩
        refine ⟨fun _ => 1, measurable_const, Eventually.of_forall (fun _ => zero_le_one),
                integrable_const 1, ?_, ?_⟩
        · simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, zero_lt_one]
        · have h1_int : ∫ ω, (1 : ℝ) ∂μ = 1 := by simp [integral_const, probReal_univ]
          have h1_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < (1 : ℝ) := Eventually.of_forall (fun _ _ => one_pos)
          rw [integralYLogT_of_pos_on_Y Y (fun _ => 1) h1_pos_on_Y]
          simp only [Real.log_one, h1_int, sub_self, mul_zero, integral_const, smul_zero]
          rfl
      · -- All elements ≤ 0
        intro x hx
        obtain ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, hx_eq⟩ := hx
        by_cases hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω
        · rw [integralYLogT_of_pos_on_Y Y T hT_pos_on_Y] at hx_eq
          rw [hx_eq]
          have h_int_zero : ∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ = 0 := by
            have h_ae : (fun ω => Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ))) =ᵐ[μ]
                        (fun _ => (0 : ℝ)) := by
              filter_upwards [hY_zero] with ω hω
              simp [hω]
            rw [integral_congr_ae h_ae, integral_const, smul_zero]
          simp [h_int_zero]
        · rw [integralYLogT_eq_bot Y T hT_pos_on_Y] at hx_eq
          rw [hx_eq]
          exact bot_le
  · -- Case E[Y] > 0
    have hY_mean_pos : 0 < ∫ ω, Y ω ∂μ := by
      apply (integral_nonneg_of_ae hY_nn).lt_of_ne'
      exact hY_mean
    apply le_antisymm
    · -- entropy ≤ sSup: entropy is in the set
      have h_mem := entropy_mem_dualEntropySetT Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int
      exact le_csSup (dualEntropySetT_bddAbove Y hY_meas hY_nn hY_int hY_log_int) h_mem
    · -- sSup ≤ entropy: all elements ≤ entropy
      apply csSup_le (dualEntropySetT_nonempty Y hY_meas hY_nn hY_int hY_mean_pos hY_log_int)
      intro x hx
      exact dualEntropySetT_le_entropy Y hY_meas hY_nn hY_int hY_log_int x hx
end LogSobolev

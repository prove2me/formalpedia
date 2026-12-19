-- Prove2me | solution 1 for CVQKD.Components.unconditional_squeezedCoeffZ
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:36:28.37095+00:00
-- url     : https://prove2.me/submissions/273ec500-50ad-4314-94a5-24376510a443

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_80.hex_8f.Thm_CVQKD_Components_covarianceDeterminant_eq_inv_precision
import Theorems.hex_6c.hex_14.Thm_CVQKD_Components_covarianceDeterminant_pos
import Theorems.hex_d2.hex_7d.Thm_CVQKD_Components_thermalParameterProduct_one_sub_ratios
import Theorems.hex_73.hex_33.Thm_CVQKD_Components_thermalParameterProduct_squeezedGap

noncomputable section

/-! Every coefficient of the squeezed thermal kernel equals the actual AB
precision coefficient, with the original conjugation convention retained. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    squeezedThermalCoeffZ (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) = precisionCorrelation Λ := by
  have hp := (thermalParameterProduct_pos Λ hΛ).ne'
  have hq := (covarianceDeterminant_pos Λ hΛ).ne'
  have hk := (unconditionalSqueezing_gap_pos Λ hΛ).ne'
  have hrr : 1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ =
      2 * spectralDiscriminant Λ / thermalParameterProduct Λ := by
    apply (eq_div_iff hp).mpr
    simpa only [mul_comm] using thermalParameterProduct_one_sub_ratios Λ hΛ
  have hgap : squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) =
      4 * covarianceDeterminant Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2) / thermalParameterProduct Λ := by
    apply (eq_div_iff hp).mpr
    simpa only [mul_comm] using thermalParameterProduct_squeezedGap Λ hΛ
  calc
    _ = conj (recordedCorrelation Λ) / (covarianceDeterminant Λ : ℂ) := by
      unfold squeezedThermalCoeffZ
      rw [hrr, hgap]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hp, Complex.ofReal_ne_zero.mpr hq,
        Complex.ofReal_ne_zero.mpr hk]
      linear_combination 2 * unconditionalSqueezing_discriminant Λ hΛ
    _ = _ := by
      rw [recordedCorrelation_eq_precision Λ hΛ, covarianceDeterminant_eq_inv_precision Λ hΛ]
      simp only [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply,
        Complex.ofReal_div, Complex.ofReal_one]
      field_simp [Complex.ofReal_ne_zero.mpr (precisionDeterminant_pos Λ hΛ).ne']

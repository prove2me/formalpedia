-- Prove2me | solution 1 for CVQKD.Components.unconditional_squeezedCoeffB
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:37:00.324692+00:00
-- url     : https://prove2.me/submissions/cf42fe38-e1bd-4dc6-97a1-eb5173919d22

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_80.hex_8f.Thm_CVQKD_Components_covarianceDeterminant_eq_inv_precision
import Theorems.hex_57.hex_2b.Thm_CVQKD_Components_unconditional_scale_div_thermalGap

noncomputable section

/-! Every coefficient of the squeezed thermal kernel equals the actual AB
precision coefficient, with the original conjugation convention retained. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    squeezedThermalCoeffB (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) = 1 - bobPrecision Λ := by
  unfold squeezedThermalCoeffB
  rw [mul_div_assoc, unconditional_scale_div_thermalGap Λ hΛ, ← mul_div_assoc,
    thermalSecondRatio_parameterProduct Λ hΛ,
    covarianceDeterminant_eq_inv_precision Λ hΛ, aliceVariance_eq_precision Λ hΛ]
  field_simp [(precisionDeterminant_pos Λ hΛ).ne']

-- Prove2me | solution 1 for CVQKD.Components.unconditional_scale_div_thermalGap
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:36:27.257089+00:00
-- url     : https://prove2.me/submissions/6790577d-ca86-4ca7-b1fd-4178130a005e

import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_6c.hex_14.Thm_CVQKD_Components_covarianceDeterminant_pos
import Theorems.hex_73.hex_33.Thm_CVQKD_Components_thermalParameterProduct_squeezedGap

noncomputable section

/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (1 - ‖unconditionalSqueezing Λ‖ ^ 2) /
      squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
        (unconditionalSqueezing Λ) = thermalParameterProduct Λ / (4 * covarianceDeterminant Λ) := by
  apply (div_eq_div_iff (unconditional_thermalGap_pos Λ hΛ).ne'
    (mul_pos (by norm_num) (covarianceDeterminant_pos Λ hΛ)).ne').mpr
  nlinarith [thermalParameterProduct_squeezedGap Λ hΛ]

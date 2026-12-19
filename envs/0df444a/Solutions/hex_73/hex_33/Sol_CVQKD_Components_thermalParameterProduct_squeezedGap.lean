-- Prove2me | solution 1 for CVQKD.Components.thermalParameterProduct_squeezedGap
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:08.435294+00:00
-- url     : https://prove2.me/submissions/fd980524-8624-4437-af30-671395e26730

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_d2.hex_7d.Thm_CVQKD_Components_thermalParameterProduct_one_sub_ratios

noncomputable section

section
/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/

open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock

private theorem covarianceDeterminant_parameterProduct (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    4 * covarianceDeterminant Λ = thermalParameterProduct Λ +
      quantumA Λ + quantumB Λ - spectralDiscriminant Λ := by
  have hp := symplecticFirst_mul_second Λ hΛ
  have hs := symplecticFirst_add_second Λ
  unfold covarianceDeterminant quantumA quantumB at *
  unfold thermalParameterProduct
  nlinarith
end CVQKD.Components
end

/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    thermalParameterProduct Λ * squeezedThermalGap (unconditionalFirstRatio Λ)
      (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ) =
      4 * covarianceDeterminant Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2) := by
  have hk := (eq_div_iff (squeezingDenominator_pos Λ hΛ).ne').mp
    (unconditionalSqueezing_norm_sq Λ hΛ)
  have hc : 2 * spectralDiscriminant Λ * ‖unconditionalSqueezing Λ‖ ^ 2 =
      (quantumA Λ + quantumB Λ - spectralDiscriminant Λ) *
        (1 - ‖unconditionalSqueezing Λ‖ ^ 2) := by
    unfold squeezingDenominator at hk
    nlinarith
  calc
    _ = thermalParameterProduct Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2) +
        ‖unconditionalSqueezing Λ‖ ^ 2 *
          (thermalParameterProduct Λ * (1 - unconditionalFirstRatio Λ * unconditionalSecondRatio Λ)) := by
      unfold squeezedThermalGap
      ring
    _ = (thermalParameterProduct Λ + quantumA Λ + quantumB Λ - spectralDiscriminant Λ) *
        (1 - ‖unconditionalSqueezing Λ‖ ^ 2) := by
      rw [thermalParameterProduct_one_sub_ratios Λ hΛ, mul_comm _ (2 * spectralDiscriminant Λ), hc]
      ring
    _ = _ := by rw [← covarianceDeterminant_parameterProduct Λ hΛ]

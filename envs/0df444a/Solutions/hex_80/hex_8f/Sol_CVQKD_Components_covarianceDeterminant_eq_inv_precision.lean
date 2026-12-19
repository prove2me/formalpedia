-- Prove2me | solution 1 for CVQKD.Components.covarianceDeterminant_eq_inv_precision
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:48.682487+00:00
-- url     : https://prove2.me/submissions/1db55512-52a5-4e7d-8a3b-e95249ca9876

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

noncomputable section

/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : covarianceDeterminant Λ =
      1 / precisionDeterminant Λ := by
  unfold covarianceDeterminant
  rw [aliceVariance_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ,
    recordedCorrelation_norm_sq_eq_precision Λ hΛ]
  have h := precisionDeterminant_eq Λ hΛ
  field_simp [(precisionDeterminant_pos Λ hΛ).ne']
  nlinarith

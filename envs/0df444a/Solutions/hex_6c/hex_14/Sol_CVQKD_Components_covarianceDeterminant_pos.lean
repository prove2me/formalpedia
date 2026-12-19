-- Prove2me | solution 1 for CVQKD.Components.covarianceDeterminant_pos
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:32.853558+00:00
-- url     : https://prove2.me/submissions/5096fb65-9baa-4d98-93f2-22d146fbe059

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_80.hex_8f.Thm_CVQKD_Components_covarianceDeterminant_eq_inv_precision

noncomputable section

/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < covarianceDeterminant Λ := by
  rw [covarianceDeterminant_eq_inv_precision Λ hΛ]
  exact one_div_pos.mpr (precisionDeterminant_pos Λ hΛ)

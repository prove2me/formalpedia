-- Prove2me | solution 1 for CVQKD.Components.actualABMarginal_squeezedBasis_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:46.928702+00:00
-- url     : https://prove2.me/submissions/cd737813-4fc2-4038-be55-c083cdd8d1ed

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Theorems.hex_38.hex_66.Thm_CVQKD_Components_actualABMarginal_kernel
import Theorems.hex_54.hex_61.Thm_CVQKD_Components_squeezedThermalOperator_kernel
import Theorems.hex_58.hex_63.Thm_CVQKD_Components_twoModeThermalOperator_eigen
import Theorems.hex_e9.hex_92.Thm_CVQKD_Components_unconditional_squeezedCoeffA
import Theorems.hex_66.hex_68.Thm_CVQKD_Components_unconditional_squeezedCoeffB
import Theorems.hex_06.hex_bd.Thm_CVQKD_Components_unconditional_squeezedCoeffC
import Theorems.hex_ba.hex_45.Thm_CVQKD_Components_unconditional_squeezedCoeffZ

noncomputable section

section
/-! The actual full honest AB marginal equals the prescribed squeezed thermal
operator. Equality is obtained from every off-diagonal coherent matrix element. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem oneCopyAB_norm_sq_coordinates (α : Amplitudes (ABModes 1)) :
    ‖α‖ ^ 2 = ‖α (0,0)‖ ^ 2 + ‖α (0,1)‖ ^ 2 := by
  simpa only [twoModeAmplitude_eq] using twoModeAmplitude_norm_sq (α (0,0), α (0,1))

private theorem actualABMarginal_eq_squeezedThermal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    actualABMarginal Λ = squeezedThermalOperator (unconditionalFirstRatio Λ)
      (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ)
        (unconditionalSqueezing_norm_lt_one Λ hΛ) := by
  apply operator_injective
  apply operator_eq_of_opticalKernel_eq
  intro α β
  rw [actualABMarginal_kernel Λ hΛ]
  have hk := squeezedThermalOperator_kernel
    (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ)
    (unconditionalSqueezing_norm_lt_one Λ hΛ) (α (0,0), α (0,1)) (β (0,0), β (0,1))
  simp only [twoModeCoherent, twoModeAmplitude_eq] at hk
  rw [hk, squeezedThermalKernel, unconditional_squeezedCoeffC Λ hΛ,
    unconditional_squeezedCoeffA Λ hΛ, unconditional_squeezedCoeffB Λ hΛ,
    unconditional_squeezedCoeffZ Λ hΛ, actualABKernel, oneCopyAB_norm_sq_coordinates α,
    oneCopyAB_norm_sq_coordinates β]
  congr 2
  push_cast
  ring
end CVQKD.Components
end

/-! The actual full honest AB marginal equals the prescribed squeezed thermal
operator. Equality is obtained from every off-diagonal coherent matrix element. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) :
    operator (actualABMarginal Λ)
      (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k)) =
      (twoModeThermalWeight (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) k : ℂ) •
        squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k) := by
  let S := squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ)
  rw [actualABMarginal_eq_squeezedThermal Λ hΛ, squeezedThermalOperator_apply]
  change S (operator (twoModeThermalOperator (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ))
    ((S : Space (ABModes 1) →L[ℂ] Space (ABModes 1)).adjoint (S (twoModeBasis k)))) = _
  rw [S.adjoint_eq_symm]
  change S (operator (twoModeThermalOperator (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ))
    (S.symm (S (twoModeBasis k)))) = _
  rw [S.symm_apply_apply,
    twoModeThermalOperator_eigen (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
      (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ), map_smul]

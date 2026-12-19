-- Prove2me | solution 1 for CVQKD.Components.normalizedOneCopyBobVector_eveMarginal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:14.956489+00:00
-- url     : https://prove2.me/submissions/488e7f4a-6bd9-438b-89fc-d959f0da3fc8

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_35.hex_d4.Thm_CVQKD_Components_oneCopyBobVector_aliceBra
import Theorems.hex_67.hex_3c.Thm_CVQKD_Purification_pureEveMarginal_smul
import Theorems.hex_74.hex_10.Thm_CVQKD_Purification_pureMarginal_eq_volumeDensityIntegral

noncomputable section

section
/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem bobDensity_one_eq_pureMarginal (Λ : ParameterMatrix) (y : Outcome 1) :
    bobDensity 1 Λ y = Real.pi⁻¹ • pureEveMarginal (oneCopyBobVector Λ y) := by
  rw [bobDensity, pureMarginal_eq_volumeDensityIntegral]
  simp only [Fintype.card_fin, pow_one, smul_smul]
  simp_rw [componentDensity_eq_retainedVector, Set.indicator_univ,
    ← oneCopyBobVector_aliceBra]
  rw [densityIntegral_smul (opticalPureColumns_integrable_volume (oneCopyBobVector Λ y))
    (Filter.Eventually.of_forall fun _ => rankOneHermitian_positive _) (by positivity)]
  congr 1
  norm_num [pow_two, mul_inv]
end CVQKD.Components
end

/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    pureEveMarginal (normalizedOneCopyBobVector Λ y) = bobConditional 1 Λ y := by
  rw [normalizedOneCopyBobVector, pureEveMarginal_smul,
    bobNormalization_coefficient_sq Λ hΛ y, bobConditional, bobDensity_one_eq_pureMarginal,
    smul_smul, mul_inv_rev]

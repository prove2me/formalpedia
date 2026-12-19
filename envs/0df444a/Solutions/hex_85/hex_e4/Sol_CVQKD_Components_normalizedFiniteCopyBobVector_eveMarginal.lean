-- Prove2me | solution 1 for CVQKD.Components.normalizedFiniteCopyBobVector_eveMarginal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:51.929953+00:00
-- url     : https://prove2.me/submissions/ac9220df-2a05-477c-8b6d-d52cbd3e0cb0

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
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
import Theorems.hex_af.hex_3d.Thm_CVQKD_Components_finiteCopyBobVector_aliceBra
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
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem bobDensity_eq_finiteCopyPureMarginal (Λ : ParameterMatrix) (y : Outcome n) :
    bobDensity n Λ y = (Real.pi ^ n)⁻¹ • pureEveMarginal (finiteCopyBobVector n Λ y) := by
  rw [bobDensity, pureMarginal_eq_volumeDensityIntegral]
  simp only [Fintype.card_fin, smul_smul]
  simp_rw [componentDensity_eq_retainedVector, Set.indicator_univ,
    ← finiteCopyBobVector_aliceBra n]
  rw [densityIntegral_smul (opticalPureColumns_integrable_volume (finiteCopyBobVector n Λ y))
    (Filter.Eventually.of_forall fun _ => rankOneHermitian_positive _) (by positivity)]
  congr 1
  rw [show 2 * n = n * 2 by omega, pow_mul, pow_two, mul_inv]
end CVQKD.Components
end

/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    pureEveMarginal (normalizedFiniteCopyBobVector n Λ y) = bobConditional n Λ y := by
  rw [normalizedFiniteCopyBobVector, pureEveMarginal_smul,
    finiteCopyBobNormalization_coefficient_sq n Λ hΛ y, bobConditional, bobDensity_eq_finiteCopyPureMarginal n,
    smul_smul, mul_inv_rev]

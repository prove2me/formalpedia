-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThreeC.ax_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:37.192271+00:00
-- url     : https://prove2.me/submissions/8fd8fd70-ed0c-493c-88d5-57cec2a915ea

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Definitions.hex_da.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentThird
import Theorems.hex_2b.hex_d8.Thm_GlobalTheory_CompanionTheory_PerUThreeC_Gy_sm
import Theorems.hex_88.hex_09.Thm_GlobalTheory_CompanionTheory_PerUThreeC_Ax_eq
import Theorems.hex_96.hex_1c.Thm_GlobalTheory_CompanionTheory_GodementFE_measurable_ph
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThreeC
namespace GlobalTheory.CompanionTheory.PerUThreeC
theorem _root_.solution (k : ℕ) (Ψ : Sw) (h : M22) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    StronglyMeasurable (Ax k Ψ h M) := by
  have hT : StronglyMeasurable fun p : (Fin 2 → ℂ) × ℂ => ph (4 * (k : ℤ) - 4) p.2 :=
    ((measurable_ph _).comp measurable_snd).stronglyMeasurable
  have hH : StronglyMeasurable fun x : Fin 2 → ℂ => ∫ t : ℂ, ph (4 * (k : ℤ) - 4) t * Gy Ψ h M x t :=
    (hT.mul (Gy_sm Ψ h M)).integral_prod_right'
  exact (funext (Ax_eq k Ψ h M) : Ax k Ψ h M = _) ▸ hH.const_mul _
end GlobalTheory.CompanionTheory.PerUThreeC

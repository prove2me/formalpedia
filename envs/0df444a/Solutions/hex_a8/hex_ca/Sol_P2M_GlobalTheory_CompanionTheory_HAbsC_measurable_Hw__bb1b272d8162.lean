-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_HAbsC_measurable_Hw__bb1b272d8162
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:46.862467+00:00
-- url     : https://prove2.me/submissions/83bfe6ab-f6ac-4e78-8c37-f44956490fd8

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_9a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteHIntegralComplex
import Theorems.hex_96.hex_1c.Thm_GlobalTheory_CompanionTheory_GodementFE_measurable_ph
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_CompanionTheory_GodementFE_stronglyMeasurable_whittakerGL2_diag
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HAbsC
namespace GlobalTheory.CompanionTheory.HAbsC
theorem _root_.solution (k : ℕ) (n : ℤ) (s : ℂ) (f : SchwartzMap (Fin 2 → ℂ) ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    AEStronglyMeasurable (fun v : ℂ => W2 k f (d2 (-v) * g) * ph (-n) v *
      ((‖v‖ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 - s)) volume := by
  refine StronglyMeasurable.aestronglyMeasurable ?_
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.mul (Measurable.mul ?_ (measurable_ph _)) ?_
  · exact ((stronglyMeasurable_whittakerGL2_diag k f g).comp_measurable measurable_neg).measurable
  · exact (Complex.measurable_ofReal.comp (by fun_prop)).pow_const _
end GlobalTheory.CompanionTheory.HAbsC

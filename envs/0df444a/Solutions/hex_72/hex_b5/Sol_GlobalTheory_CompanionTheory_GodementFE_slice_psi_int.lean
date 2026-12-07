-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.slice_psi_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:08.197344+00:00
-- url     : https://prove2.me/submissions/041e15d5-56e5-47d6-8177-1209f30857bf

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_psiC
import Theorems.hex_32.hex_c6.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_psiC
import Theorems.hex_d9.hex_f8.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_slice
import Theorems.hex_d5.hex_21.Thm_GlobalTheory_CompanionTheory_GodementFE_slice_int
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
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x ξ : ℂ) :
    Integrable fun u : ℂ => f ![x, u] * psiC (-(u * ξ)) := by
  refine (slice_int f x).norm.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact ((continuous_slice f x).mul (continuous_psiC.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, norm_psiC, mul_one]
end GlobalTheory.CompanionTheory.GodementFE

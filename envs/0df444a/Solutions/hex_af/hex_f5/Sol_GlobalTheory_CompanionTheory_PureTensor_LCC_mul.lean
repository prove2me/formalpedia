-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PureTensor.LCC.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:39:59.88949+00:00
-- url     : https://prove2.me/submissions/a55bd7a1-ab96-4d75-9927-7bedcba8601a

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor
namespace GlobalTheory.CompanionTheory.PureTensor
namespace LCC
theorem _root_.solution {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : LCC f) (hg : LCC g) :
    LCC (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, hf.2.mul_right⟩
end LCC
end GlobalTheory.CompanionTheory.PureTensor

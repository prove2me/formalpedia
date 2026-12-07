-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaHaar.hI_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:10.587937+00:00
-- url     : https://prove2.me/submissions/16b5dd96-536b-40a4-8b7c-29b28f2eb10f

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_f4.hex_01.Thm_GlobalTheory_CompanionTheory_GIntIw_diag_unit_mem_integral_gl_two
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2
import Theorems.hex_66.hex_b1.Thm_GroundTheory_LocalField_modulus_eq_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
attribute [local instance] finite_restrict
attribute [local instance] haar_inst
attribute [local instance] right_inst
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.IwaHaar
theorem _root_.solution {p : Fˣ × Fˣ × GL (Fin 2) F} (hp : p.2.2 ∈ GLnLocal.integralGL F 2)
    (h1 : modulus (p.1 : F) = 1) (h2 : modulus (p.2.1 : F) = 1) :
    hI p ∈ GLnLocal.integralGL F 2 := by
  have h3 : modulus ((p.1 * p.2.1 : Fˣ) : F) = 1 := by
    rw [Units.val_mul, modulus_mul, h1, h2, one_mul]
  exact mul_mem (GlobalTheory.CompanionTheory.GIntIw.diag_unit_mem_integral_gl_two (modulus_eq_one_iff.1 h3).2
    (modulus_eq_one_iff.1 h2).2) hp
end GlobalTheory.CompanionTheory.IwaHaar

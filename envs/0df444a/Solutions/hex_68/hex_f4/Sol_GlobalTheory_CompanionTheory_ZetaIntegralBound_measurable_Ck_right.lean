-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZetaIntegralBound.measurable_Ck_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:27.713662+00:00
-- url     : https://prove2.me/submissions/6f0906bd-b35d-4e40-a10e-460570ec34ec

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_cb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFiniteStatement
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFiniteStatement
import Definitions.hex_34.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBounded
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFinite
import Theorems.hex_22.hex_cf.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_measurable_Ck
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZetaIntegralBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.ZetaIntegralBound
theorem _root_.solution (R ε : ℝ) (g : GL (Fin 2) F) : Measurable (Ck (F := F) R ε g) :=
  Measurable.comp (g := fun q : GL (Fin 2) F × GL (Fin 2) F => Ck R ε q.1 q.2)
    (f := fun k : GL (Fin 2) F => (g, k)) (measurable_Ck R ε) measurable_prodMk_left
end GlobalTheory.CompanionTheory.ZetaIntegralBound

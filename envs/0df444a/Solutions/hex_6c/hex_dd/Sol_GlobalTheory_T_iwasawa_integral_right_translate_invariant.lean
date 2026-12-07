-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_integral_right_translate_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:19:51.16259+00:00
-- url     : https://prove2.me/submissions/94fd32d7-467a-41fc-89ec-f04e1d4f8185

import Mathlib
import Definitions.hex_19.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Theorems.hex_c5.hex_1f.Thm_GlobalTheory_CompanionTheory_IwaHaar_main
import Theorems.hex_47.hex_60.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_main
import Theorems.hex_e2.hex_0f.Thm_GlobalTheory_CompanionTheory_RInvL_main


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ForS fun F _ _ _ _ _ _ ψ => ∀ f : GL (Fin 2) F → ENNReal, Measurable f → (∀ x h, f (uni2 x * h) = f h) →
  ∀ g : GL (Fin 2) F, ∫⁻ p, ENNReal.ofReal (wR p) * f (hI p * g) ∂mIw ψ = ∫⁻ p, ENNReal.ofReal (wR p) * f (hI p) ∂mIw ψ := by
  first | exact @GlobalTheory.CompanionTheory.RInvL.main | exact GlobalTheory.CompanionTheory.RInvL.main | (intros; apply GlobalTheory.CompanionTheory.RInvL.main <;> assumption)
end _root_.GlobalTheory.T

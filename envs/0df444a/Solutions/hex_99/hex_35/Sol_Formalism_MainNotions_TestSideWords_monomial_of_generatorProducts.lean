-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.monomial_of_generatorProducts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:18:27.689641+00:00
-- url     : https://prove2.me/submissions/c0e279b1-0560-4822-9591-51d021396f83

import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Theorems.hex_39.hex_86.Thm_Formalism_MainNotions_TestSideWords_monomialAt_of_generatorProductsAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : Lemma5aGeneratorProducts D CLa Ck Crk Cdeg) :
    Lemma5aMonomial D CLa Ck Crk Cdeg := by
  intro hA
  obtain ⟨C1, hC1, hst⟩ := h hA
  exact ⟨C1, hC1, fun C hC => monomialAt_of_generatorProductsAt C CLa (hst C hC)⟩
end Formalism.MainNotions.TestSideWords

-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.memCondition_of_theoremII
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:38:44.374719+00:00
-- url     : https://prove2.me/submissions/feb5d905-d007-4fde-af24-2259febc6b53

import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Theorems.hex_c5.hex_23.Thm_Formalism_MainNotions_TestSideWords_memAt_of_wordConditionAt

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h5 : Lemma5aTheoremII D CLa Ck Crk Cdeg)
    (hW : RestWord D CLa Ck Crk Cdeg) : RestMEM D CLa Ck Crk Cdeg := by
  intro hA
  obtain ⟨C₁, h1, h5'⟩ := h5 hA
  obtain ⟨C₂, _, hW'⟩ := hW hA
  refine ⟨max C₁ C₂, lt_max_of_lt_left h1, fun C hC => ?_⟩
  exact memAt_of_wordConditionAt C CLa (h5' C (le_trans (le_max_left _ _) hC)) (hW' C (le_trans (le_max_right _ _) hC))
end Formalism.MainNotions.TestSideWords

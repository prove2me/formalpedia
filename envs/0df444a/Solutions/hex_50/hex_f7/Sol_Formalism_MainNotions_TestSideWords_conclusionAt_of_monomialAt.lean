-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.conclusionAt_of_monomialAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:38:20.514906+00:00
-- url     : https://prove2.me/submissions/b01a8563-6c4b-40db-8706-309e66ae436a

import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Theorems.hex_5e.hex_18.Thm_Formalism_MainNotions_TestSideWords_symP_eq_sum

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
theorem _root_.solution (C CLa : ℝ) (h : Lemma5aMonomialAt C CLa) : Lemma5aAt C CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h' x lam0 aT bT a Y cpp c0 Dp cStar K _ _ hk hrk
    F nb B hD b
  rw [symP_eq_sum]
  refine Submodule.sum_mem (memSub 0 (1 / 8) p O hk F (flatDeg lam0) Y (orbitWindowCount r de h' x) (goodG' r de h' x)
    (cPrime n' r TT.card c0 cpp cStar)) fun ga hga => Submodule.smul_mem _ _ ?_
  exact h p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h' x lam0 aT bT a Y cpp c0 Dp cStar K hk hrk F nb B hD b ga hga
end Formalism.MainNotions.TestSideWords

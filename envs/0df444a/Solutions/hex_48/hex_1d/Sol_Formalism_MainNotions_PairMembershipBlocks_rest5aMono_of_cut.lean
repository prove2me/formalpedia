-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.rest5aMono_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:48:25.165305+00:00
-- url     : https://prove2.me/submissions/6bcd3839-6ad6-4cba-8930-3627abe5d938

import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Theorems.hex_71.hex_3a.Thm_Formalism_MainNotions_PairMembershipBlocks_rest5aPairBStep_of
import Theorems.hex_23.hex_9e.Thm_Formalism_MainNotions_PairMembershipBlocks_rest5aMono_of_B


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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (hT : RestT) (hN : RestN) (hTh : RestTh) (hP : RestPl) (hSP : RestSP)
    (hAr : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ CLa : ℝ, RestArithStep C CLa)
    (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : Lemma5aMonomial D CLa Ck Crk Cdeg := by
  apply rest5aMono_of_B
  intro _
  obtain ⟨C₁, hC₁, hC⟩ := hAr
  exact ⟨C₁, hC₁, fun C hC' => rest5aPairBStep_of hT hN hTh hP hSP C CLa (hC C hC' CLa)⟩
end Formalism.MainNotions.PairMembershipBlocks

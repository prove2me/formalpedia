-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.max_three_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:14:32.617648+00:00
-- url     : https://prove2.me/submissions/0d6d0942-3b7a-43e5-9699-22ac305ee31b

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial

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
theorem _root_.solution {a b c a' b' c' t : ℝ} (ha : a ≤ a' + t) (hb : b ≤ b' + t) (hc : c ≤ c' + t) :
    max a (max b c) ≤ max a' (max b' c') + t := by
  refine max_le (le_trans ha ?_) (max_le (le_trans hb ?_) (le_trans hc ?_))
  · exact add_le_add_left (le_max_left _ _) _
  · exact add_le_add_left (le_trans (le_max_left _ _) (le_max_right _ _)) _
  · exact add_le_add_left (le_trans (le_max_right _ _) (le_max_right _ _)) _
end Formalism.MainNotions.PairMembershipBlocks

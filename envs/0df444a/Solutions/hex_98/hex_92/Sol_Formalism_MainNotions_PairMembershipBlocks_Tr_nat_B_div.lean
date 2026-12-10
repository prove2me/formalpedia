-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.nat_B_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:06.045488+00:00
-- url     : https://prove2.me/submissions/234525e1-e301-463f-9a97-f1abcee9c51f

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_2d.hex_39.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_nat_B_eq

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution {P e t : ℕ} (h : t + 1 = P) (he : e % P = t) : (e + 1) / P = e / P + 1 := by
  rw [nat_B_eq h he, Nat.mul_div_cancel_left _ (by omega)]
end Formalism.MainNotions.PairMembershipBlocks.Tr

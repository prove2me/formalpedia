-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.twoPow_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:15.695301+00:00
-- url     : https://prove2.me/submissions/5629113d-2177-44f6-b013-f95990dadd0c

import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem
import Definitions.hex_20.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_XXgZeroP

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
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G2
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  [NeZero r] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (j : ZMod J) (m : Fin r) : 0 < Dt.P j m := pow_pos (Nat.Prime.pos Fact.out) _
end Formalism.MainNotions.PairMembershipBlocks

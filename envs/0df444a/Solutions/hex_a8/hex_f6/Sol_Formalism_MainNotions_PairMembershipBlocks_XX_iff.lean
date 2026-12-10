-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.XX_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:17.512486+00:00
-- url     : https://prove2.me/submissions/c4be9043-4998-41e1-9e77-304cd35d93dd

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
variable [NeZero J] [NeZero r]
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (Dt : SignedChainData p O r J) (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) :
    Dt.XX F ↔ XXg Dt Dt.d Dt.th Dt.thL F := Iff.rfl
end Formalism.MainNotions.PairMembershipBlocks

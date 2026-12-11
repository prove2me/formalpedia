-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.G2.zstep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:37:12.21709+00:00
-- url     : https://prove2.me/submissions/ffc13452-ade0-41cf-96d6-f11e31d1e520

import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_52.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FrameZeroLe
import Theorems.hex_5c.hex_9e.Thm_Formalism_MainNotions_PairMembershipBlocks_G2_frame_zero_le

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.PairMembershipBlocks.G2
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.PairMembershipBlocks.G2
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (a : ℤ) : Fr.fr a (r - 1) < Fr.fr (a + 1) (r - 1) := (hV.2.2.2.1 a).trans_le (frame_zero_le hV (a + 1))
end Formalism.MainNotions.PairMembershipBlocks.G2

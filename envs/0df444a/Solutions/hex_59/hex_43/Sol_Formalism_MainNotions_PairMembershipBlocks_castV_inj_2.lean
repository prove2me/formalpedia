-- Prove2me | solution 2 for Formalism.MainNotions.PairMembershipBlocks.castV_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:03.964315+00:00
-- url     : https://prove2.me/submissions/be7fdfee-813a-4e99-af54-9a51f0426eb6

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt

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
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution {n' m r K : ℕ} (hk : m + 1 = r + K) : Function.Injective (castV (n' := n') hk) := by
  intro u v huv
  have h1 : (castV hk u).1 = (castV hk v).1 := congrArg Prod.fst huv
  have h2 : (castV hk u).2 = (castV hk v).2 := congrArg Prod.snd huv
  exact Prod.ext h1 (Fin.cast_injective hk.symm h2)
end Formalism.MainNotions.PairMembershipBlocks

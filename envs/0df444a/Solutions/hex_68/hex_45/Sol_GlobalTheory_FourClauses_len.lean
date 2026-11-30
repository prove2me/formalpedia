-- Prove2me | solution 1 for GlobalTheory.FourClauses.len
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:30:03.954941+00:00
-- url     : https://prove2.me/submissions/d1a66c88-d0a5-44aa-b980-860ab80d6064

import Mathlib
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_bb.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideFurther

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FourClauses
namespace GlobalTheory.FourClauses
theorem _root_.solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.StandardFunctorsFiniteLength :=
  fun h k _ _ _ _ _ _ _ => ⟨fun V _ _ π hs hl => (h k).2.1 _ _ _ _ V π hs hl, fun W _ _ ρ hs hl => (h k).2.2.1 _ _ _ _ W ρ hs hl⟩
end GlobalTheory.FourClauses

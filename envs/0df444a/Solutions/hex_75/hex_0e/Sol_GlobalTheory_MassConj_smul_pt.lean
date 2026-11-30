-- Prove2me | solution 1 for GlobalTheory.MassConj.smul_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:58.201801+00:00
-- url     : https://prove2.me/submissions/c751b53a-94b3-415e-9c4c-071510c2bd42

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]
namespace GlobalTheory.MassConj
theorem _root_.solution (δ : H) (p : ConjPair H X) : (δ • p).pt = δ • p.pt := rfl
end GlobalTheory.MassConj

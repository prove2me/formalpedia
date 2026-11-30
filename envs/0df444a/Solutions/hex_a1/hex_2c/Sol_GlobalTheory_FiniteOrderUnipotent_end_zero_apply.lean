-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.end_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:27.813016+00:00
-- url     : https://prove2.me/submissions/7f460103-978b-4d2a-b9cc-8cd092170ea5

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution (x : A) : (0 : AddMonoid.End A) x = 0 := rfl
end GlobalTheory.FiniteOrderUnipotent

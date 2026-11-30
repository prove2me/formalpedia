-- Prove2me | solution 1 for GlobalTheory.IrreducibleUnitaryDensity.diag_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:05:27.591999+00:00
-- url     : https://prove2.me/submissions/77bb6291-9f75-4660-ba0f-dd7196fad94d

import Mathlib
import Definitions.hex_d6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleUnitaryVectorDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.IrreducibleUnitaryDensity
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
namespace GlobalTheory.IrreducibleUnitaryDensity
theorem _root_.solution (T : H →L[ℂ] H) (x : PiLp 2 (fun _ : Fin n => H)) (j : Fin n) :
    diag n T x j = T (x j) := rfl
end GlobalTheory.IrreducibleUnitaryDensity

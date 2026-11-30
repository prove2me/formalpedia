-- Prove2me | solution 1 for GlobalTheory.IrreducibleUnitaryDensity.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:05:21.048309+00:00
-- url     : https://prove2.me/submissions/3d0ef638-eb10-4b4b-8c62-ac66b5074328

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
theorem _root_.solution (j : Fin n) (x : H) (i : Fin n) :
    (incl j x : PiLp 2 (fun _ : Fin n => H)) i = (Pi.single j x : Fin n → H) i := rfl
end GlobalTheory.IrreducibleUnitaryDensity

-- Prove2me | solution 1 for Q794N.lb_ar_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:26.772438+00:00
-- url     : https://prove2.me/submissions/0781a621-13c5-40b9-a5da-a269ed7ac3f7

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩


end Q772
end

section
-- module Solutions.Q809L.Q794N.Stk5
/-!
# q794n: 128-bit stack stores and loads of the 512-byte frame
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- `Lb` writes keep `Ar` writes. -/
theorem lb_ar_q809l_oai {E0 m0 m : Memory} (w0 : Wrote (Ar F lo out n) E0 m0) (w : Wrote (Lb lo F) m0 m) :
    Wrote (Ar F lo out n) E0 m :=
  w0.trans_q809l (w.mono fun _ h => Or.inr h.1)

end

end Q794N
end

theorem solution : type_of% @Q794N.lb_ar_q809l_oai := @Q794N.lb_ar_q809l_oai

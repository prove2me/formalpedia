-- Prove2me | solution 1 for Q794N.shv_r_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:04.999146+00:00
-- url     : https://prove2.me/submissions/a3ca63bc-e131-402d-9d7a-0ee6d693ac1e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.FullC
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte output, part C (`0x1009874 .. 0x10098a4`) and the loop branch

The three NEON blocks' stores (the third block's input loaded after the first two blocks'
outputs), then `b.hi` back to the loop head or on to the epilogue.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem shv_r_q809l_oai (out inp : BitVec 64) (V : Vw) (j : Nat) (m : Memory) :
    (shv out inp V j m).r 0#5 = out + BitVec.ofNat 64 (64 * j) ∧
    (shv out inp V j m).r 1#5 = inp + BitVec.ofNat 64 (64 * j) ∧
    (shv out inp V j m).r 29#5 = V.r 29#5 ∧ (shv out inp V j m).r 31#5 = V.r 31#5 := by
  simp (config := { decide := true }) [shv, Poly.set]

end

end Q794N
end

theorem solution : type_of% @Q794N.shv_r_q809l_oai := @Q794N.shv_r_q809l_oai

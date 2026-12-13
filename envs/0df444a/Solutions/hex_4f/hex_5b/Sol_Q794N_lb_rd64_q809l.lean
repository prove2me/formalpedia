-- Prove2me | solution 1 for Q794N.lb_rd64_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:29.216208+00:00
-- url     : https://prove2.me/submissions/864dd7c6-7a3c-4825-9e93-512ba17fe9b8

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l

section
-- module Solutions.Q809L.Q794N.Exit512
/-!
# q794n: leaving the 512-byte loop (`0x100aadc ..`)

`adds x2, #0x200`; `d8..d15` reloaded (zero-extended); the stack rows wiped; then the epilogue
(no bytes left), the 256-byte loop (at least 192 left) or the scalar block loop. The runs after the
`ldp d` are taken from `zx8 E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- Saved-register reads survive writes below `F`. -/
theorem lb_rd64_q809l_oai (X : Cx E F lo out inp n) {m m' : Memory} (w : Wrote (Lb lo F) m m') (c : Nat)
    (hc : c + 8 ≤ 160) : m'.read64 (F + BitVec.ofNat 64 c) = m.read64 (F + BitVec.ofNat 64 c) :=
  Q772.read64_congr_q809l (P := fun x => ¬ Lb lo F x) (fun x hx => w.rd x hx) _ (fun t ht => by
    rw [Cx.fadd_q809l]
    intro h
    have := h.2
    rw [toNat_add_of_q809l F _ (by have := X.fsz; omega)] at this
    omega)

end

end Q794N
end

theorem solution : type_of% @Q794N.lb_rd64_q809l_oai := @Q794N.lb_rd64_q809l_oai

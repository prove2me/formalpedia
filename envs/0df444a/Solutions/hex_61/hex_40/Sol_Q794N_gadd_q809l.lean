-- Prove2me | solution 1 for Q794N.gadd_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:18.725472+00:00
-- url     : https://prove2.me/submissions/2471f113-05c5-4d08-a157-cedcfa08dd1f

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l

section
-- module Solutions.Q809L.Q794N.Inv512
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem gadd_q809l_oai (c d : Nat) : F - 128#64 + BitVec.ofNat 64 c + BitVec.ofNat 64 d = F - 128#64 + BitVec.ofNat 64 (c + d) :=
  Cx.fadd_q809l c d _

end

end Q794N
end

theorem solution : type_of% @Q794N.gadd_q809l_oai := @Q794N.gadd_q809l_oai

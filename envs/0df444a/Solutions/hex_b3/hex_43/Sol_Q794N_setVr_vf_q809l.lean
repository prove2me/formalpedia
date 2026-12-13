-- Prove2me | solution 1 for Q794N.setVr_vf_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:01.523045+00:00
-- url     : https://prove2.me/submissions/5a284432-e03a-4982-90ab-792ad5be3294

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.FinC512
/-!
# q794n: the end of a 512-byte pass, part C1 (`0x100aa44 .. 0x100aa60`)

NEON blocks `i + 2` and `i + 3` stored; input blocks `i + 4` and `i + 5` loaded.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem setVr_vf_q809l_oai (V : Vw) (d : BitVec 5) (x : BitVec 128) : (setVr V d x).v = vupd V.v d x := rfl

end Q794N
end

theorem solution : type_of% @Q794N.setVr_vf_q809l_oai := @Q794N.setVr_vf_q809l_oai

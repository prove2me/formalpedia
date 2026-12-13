-- Prove2me | solution 1 for Q794N.zx8_read_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:39.360813+00:00
-- url     : https://prove2.me/submissions/870c7cc7-a5a0-4142-8ac9-fe963b5c85e1

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.Epi5
/-!
# q794n: the 512-byte path's epilogue (`0x100ab38`) and the zero-extended `d8..d15` view

After `ldp d8..d15` the high halves of `v8..v15` are zero. `zx8 E` is `E` with those halves zeroed;
runs from `zx8 E` are runs from `E` (`reach_congr`), and its `Fin` gives `Fin'` for `E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem zx8_read_q809l_oai (E : State) (j : BitVec 5) (h1 : 8 ≤ j.toNat) (h2 : j.toNat ≤ 15) :
    (zx8 E).vregs.read j = ((E.vregs.read j).extractLsb' 0 64).zeroExtend 128 := by
  show (if 8 ≤ j.toNat ∧ j.toNat ≤ 15 then _ else _) = _
  rw [if_pos ⟨h1, h2⟩]

/-! ## The epilogue -/

/-! ## Flags and lanes -/

end Q794N
end

theorem solution : type_of% @Q794N.zx8_read_q809l_oai := @Q794N.zx8_read_q809l_oai

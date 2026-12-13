-- Prove2me | solution 1 for Q783.ef_ldp32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:41.597423+00:00
-- url     : https://prove2.me/submissions/6fd2b838-6e70-4e50-bba8-dfff533ae9aa

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Theorems.hex_9b.hex_56.Thm_Q772_al_gpr_q809l

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem ef_ldp32_q809l_oai (s s' : State) (d1 d2 n : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hev : evalAddrMode s (.Offset (.gpr n) off) = (ea, none))
    (hr1 : s.mem.canRead ea 4 = true) (hr2 : s.mem.canRead (ea + 4#64) 4 = true) :
    instEffects s s' (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off))
      = [.memRead ea 4, .memRead (ea + 4#64) 4] := by
  have hal' : checkAddrSPAligned s (.Offset (.gpr n) off) = true := al_gpr_q809l _ _ ⟨_, rfl⟩
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal', hev,
    pairMemWidth, MemWidth.bytes, hr1, hr2, Bool.not_true, Bool.false_eq_true, if_false,
    Bool.and_self]

end Q783
end

theorem solution : type_of% @Q783.ef_ldp32_q809l_oai := @Q783.ef_ldp32_q809l_oai

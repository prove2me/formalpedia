-- Prove2me | solution 1 for Q783.ef_str_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:46.281224+00:00
-- url     : https://prove2.me/submissions/21c859eb-dca7-4f3e-ad40-99eb46e3f3a0

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q783.ChWrapSteps
/-!
# q783: instruction steps on explicit states `st (X b) R V M pc ps` against a stop `Fk`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Execution of memory instructions on explicit states -/

theorem ef_str_q809l_oai (s s' : State) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hw : s.mem.canWrite ea sz.bytes = true) :
    instEffects s s' (.str sz rt addr) = [.memWrite ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    hal, hea, hw, Bool.not_true, Bool.false_eq_true, if_false]

end Q783
end

theorem solution : type_of% @Q783.ef_str_q809l_oai := @Q783.ef_str_q809l_oai

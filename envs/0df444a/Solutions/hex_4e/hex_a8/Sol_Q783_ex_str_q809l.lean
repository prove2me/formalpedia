-- Prove2me | solution 1 for Q783.ex_str_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:13.322792+00:00
-- url     : https://prove2.me/submissions/ed1dbacf-9a61-48a5-b010-cdd868c86877

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q783.ChWrapSteps
/-!
# q783: instruction steps on explicit states `st (X b) R V M pc ps` against a stop `Fk`
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Execution of memory instructions on explicit states -/

theorem ex_str_q809l_oai (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64) (ps : PState)
    (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea v : BitVec 64)
    (hal : checkAddrSPAligned (st e R V M pc ps) addr = true)
    (hea : evalAddrMode (st e R V M pc ps) addr = (ea, none)) (hw : M.canWrite ea sz.bytes = true)
    (hv : (st e R V M pc ps).readReg64 rt = v) :
    execInstPure (.str sz rt addr) (st e R V M pc ps)
      = st e R V (M.writeSized sz ea v) (pc + 4#64) ps := by
  simp only [execInstPure, execStr, hal, hea, Bool.not_true, Bool.false_eq_true, if_false, hv]
  have : (st e R V M pc ps).mem = M := rfl
  rw [this, hw]
  rfl

end Q783
end

theorem solution : type_of% @Q783.ex_str_q809l_oai := @Q783.ex_str_q809l_oai

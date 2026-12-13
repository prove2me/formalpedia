-- Prove2me | solution 1 for Q772.evalAddrMode_st_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:22.958175+00:00
-- url     : https://prove2.me/submissions/d7ebdd8d-e867-4bd7-a363-175116b98466

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.StrBase
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

/-! ## Loads and stores -/

theorem evalAddrMode_st_q809l_oai (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (n : BitVec 5) (hn : (n == 31#5) = false) :
    (st e R V M pc ps).readReg64 (.gpr n) = R.read n := by
  simp [CpuState.readReg64, st, hn]

/-! ## Address modes -/

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

/-! ## Memory written -/

end Q772
end

theorem solution : type_of% @Q772.evalAddrMode_st_q809l_oai := @Q772.evalAddrMode_st_q809l_oai

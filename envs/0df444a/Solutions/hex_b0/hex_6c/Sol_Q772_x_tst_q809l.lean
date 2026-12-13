-- Prove2me | solution 1 for Q772.x_tst_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:02.717605+00:00
-- url     : https://prove2.me/submissions/530480f3-35b4-4807-8bc4-9898cd1ac013

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_a7.hex_74.Thm_Q772_evalAddrMode_st_q809l

section
-- module Solutions.Q809L.Q772.StrAlu
/-!
# q772: register and control-flow instructions on explicit states
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem rr64 (h : (n == 31#5) = false) :
    (st e R V M pc ps).readReg .W64 (.gpr n) = R.read n :=
  evalAddrMode_st_q809l _ _ _ _ _ _ _ h

theorem wr64z (w : Width) (v : BitVec 64) :
    (st e R V M pc ps).writeReg w .xzr v = st e R V M pc ps := rfl

theorem adv : (st e R V M pc ps).advancePC = st e R V M (pc + 4#64) ps := rfl
theorem setps (q : PState) : (st e R V M pc ps).setPState q = st e R V M pc q := rfl

/-! ## 64-bit arithmetic -/

/-! ## 32-bit -/

/-! ## Control flow -/

end Q772
end

section
-- module Solutions.Q809L.Q772.CopyAlu
/-!
# q772: more register instructions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem x_tst_q809l_oai (hn : (n == 31#5) = false) (mask : BitVec 64) :
    execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr n) mask) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (tstPS (R.read n &&& mask)) := by
  simp only [execInstPure, execLogicalImm, rr64 hn, evalLogical, Bool.false_eq_true, if_false,
    if_true, wr64z, adv, setps, tstPS]

/-! ## Alignment arithmetic -/

end Q772
end

theorem solution : type_of% @Q772.x_tst_q809l_oai := @Q772.x_tst_q809l_oai

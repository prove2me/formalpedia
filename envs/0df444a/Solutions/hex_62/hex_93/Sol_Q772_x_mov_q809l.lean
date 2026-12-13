-- Prove2me | solution 1 for Q772.x_mov_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:01.830793+00:00
-- url     : https://prove2.me/submissions/b82cf446-bcfd-4327-9ddd-b80932edad24

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_a7.hex_74.Thm_Q772_evalAddrMode_st_q809l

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

theorem writeReg64_st (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (d : BitVec 5) (hd : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg64 (.gpr d) v = st e (R.write d v) V M pc ps := by
  simp [CpuState.writeReg64, st, hd]

/-! ## Address modes -/

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

/-! ## Memory written -/

end Q772
end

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

theorem rr64z : (st e R V M pc ps).readReg .W64 .xzr = 0#64 := rfl

theorem wr64 (h : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg .W64 (.gpr d) v = st e (R.write d v) V M pc ps :=
  writeReg64_st _ _ _ _ _ _ _ h _

theorem adv : (st e R V M pc ps).advancePC = st e R V M (pc + 4#64) ps := rfl

theorem sh0 (v : BitVec 64) : shiftVal .W64 v .LSL 0 = v := by
  show v <<< (0 % 64) = v
  simp

/-! ## 64-bit arithmetic -/

/-! ## 32-bit -/

theorem x_mov_q809l_oai (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (R.read m)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execLogicalShift, rr64z, rr64 hm, sh0, evalLogical,
    Bool.false_eq_true, if_false, BitVec.zero_or, wr64 hd, adv]

/-! ## Control flow -/

end Q772
end

theorem solution : type_of% @Q772.x_mov_q809l_oai := @Q772.x_mov_q809l_oai

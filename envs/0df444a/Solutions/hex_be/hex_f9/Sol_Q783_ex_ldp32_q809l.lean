-- Prove2me | solution 1 for Q783.ex_ldp32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:09.661865+00:00
-- url     : https://prove2.me/submissions/96ba2c02-60d2-4e29-92d2-f81713b3ddbf

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_9b.hex_56.Thm_Q772_al_gpr_q809l
import Theorems.hex_3b.hex_bb.Thm_Q772_am_off_q809l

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

theorem wr32 (h : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg .W32 (.gpr d) v
      = st e (R.write d ((v.truncate 32).zeroExtend 64)) V M pc ps :=
  writeReg64_st _ _ _ _ _ _ _ h _

theorem adv : (st e R V M pc ps).advancePC = st e R V M (pc + 4#64) ps := rfl

/-! ## 64-bit arithmetic -/

/-! ## 32-bit -/

/-! ## Control flow -/

end Q772
end

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem ex_ldp32_q809l_oai (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : R.read n + off = ea)
    (hr1 : M.canRead ea 4 = true) (hr2 : M.canRead (ea + 4#64) 4 = true) :
    execInstPure (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)) (st e R V M pc ps)
      = st e ((R.write d1 (ldVal .W32 (M.readSized .W32 false ea))).write d2
          (ldVal .W32 (M.readSized .W32 false (ea + 4#64)))) V M (pc + 4#64) ps := by
  have hev : evalAddrMode (st e R V M pc ps) (.Offset (.gpr n) off) = (ea, none) := by
    rw [am_off_q809l _ _ hn, hea]; rfl
  have hal' : checkAddrSPAligned (st e R V M pc ps) (.Offset (.gpr n) off) = true :=
    al_gpr_q809l _ _ ⟨_, rfl⟩
  have c1 : (st e R V M pc ps).mem.canRead ea 4 = true := hr1
  have c2 : (st e R V M pc ps).mem.canRead (ea + 4#64) 4 = true := hr2
  have hm : (st e R V M pc ps).mem = M := rfl
  simp only [execInstPure, execLdp, hal', hev, MemWidth.bytes, c1, c2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, hm, hr1, hr2]
  rw [wr32 h1, wr32 h2, adv]
  rfl

end Q783
end

theorem solution : type_of% @Q783.ex_ldp32_q809l_oai := @Q783.ex_ldp32_q809l_oai

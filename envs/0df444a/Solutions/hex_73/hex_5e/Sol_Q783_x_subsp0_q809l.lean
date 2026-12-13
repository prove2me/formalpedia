-- Prove2me | solution 1 for Q783.x_subsp0_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:16.805232+00:00
-- url     : https://prove2.me/submissions/185a5873-1c90-4e7e-a76b-8461bdbbe913

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem subc64' (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

theorem x_subsp0_q809l_oai (s : State) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp 0x070#12 false) s
      = { s with sp := s.sp - 0x70#64, pc := s.pc + 4#64 } := by
  have r : s.readReg .W64 .sp = s.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, if_true,
    subc64']
  rfl

end Q783
end

theorem solution : type_of% @Q783.x_subsp0_q809l_oai := @Q783.x_subsp0_q809l_oai

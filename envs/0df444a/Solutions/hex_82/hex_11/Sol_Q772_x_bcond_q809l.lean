-- Prove2me | solution 1 for Q772.x_bcond_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:00.823587+00:00
-- url     : https://prove2.me/submissions/e51df354-433d-4a76-badd-d3d496268f3d

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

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

/-! ## 64-bit arithmetic -/

/-! ## 32-bit -/

/-! ## Control flow -/

theorem x_bcond_q809l_oai (c : CondCode) (off t : BitVec 64)
    (h : (if ConditionHolds c ps then pc + off else pc + 4#64) = t) :
    execInstPure (.bCond c off) (st e R V M pc ps) = st e R V M t ps := by
  subst h
  have : (st e R V M pc ps).pstate = ps := rfl
  simp only [execInstPure, this]
  split <;> rfl

end Q772
end

theorem solution : type_of% @Q772.x_bcond_q809l_oai := @Q772.x_bcond_q809l_oai

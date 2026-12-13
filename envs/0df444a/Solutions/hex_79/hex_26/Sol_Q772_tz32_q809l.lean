-- Prove2me | solution 1 for Q772.tz32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:38.764251+00:00
-- url     : https://prove2.me/submissions/21278878-6fa2-4fc1-90f1-ba11a6386d92

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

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

theorem tz32_q809l_oai (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := x.isLt; omega

/-! ## 64-bit arithmetic -/

/-! ## 32-bit -/

/-! ## Control flow -/

end Q772
end

theorem solution : type_of% @Q772.tz32_q809l_oai := @Q772.tz32_q809l_oai

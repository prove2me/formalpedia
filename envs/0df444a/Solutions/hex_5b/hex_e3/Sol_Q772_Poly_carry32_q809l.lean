-- Prove2me | solution 1 for Q772.Poly.carry32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:02.474014+00:00
-- url     : https://prove2.me/submissions/9780800a-fe1c-4506-87c8-71672383b95f

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439

section
-- module Solutions.Q809L.Q772.PolyFinS
/-!
# q772 Poly1305: `sem` lemmas for the instructions of the final reduction
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

theorem carry32_q809l_oai (x y : BitVec 32) :
    (AddWithCarry32 x y false).2.c = decide (2 ^ 32 ≤ x.toNat + y.toNat) := by
  have e : ((if (false : Bool) then (1#33 : BitVec 33) else 0#33) +
      (y.zeroExtend 33 + x.zeroExtend 33)).toNat = x.toNat + y.toNat := by
    simp only [Bool.false_eq_true, if_false, BitVec.toNat_add, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := x.isLt
    have := y.isLt
    omega
  show (((if (false : Bool) then (1#33 : BitVec 33) else 0#33) +
      (y.zeroExtend 33 + x.zeroExtend 33))).msb = _
  rw [BitVec.msb_eq_decide, e]

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.carry32_q809l_oai := @Q772.Poly.carry32_q809l_oai

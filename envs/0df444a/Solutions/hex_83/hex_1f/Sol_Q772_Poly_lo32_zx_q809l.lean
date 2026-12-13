-- Prove2me | solution 1 for Q772.Poly.lo32_zx_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:56.696509+00:00
-- url     : https://prove2.me/submissions/355b025d-70c6-4a65-b485-55dccb433acb

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem lo32_zx_q809l_oai (x : BitVec 32) : lo32 (zx x) = x := by
  unfold lo32 zx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.lo32_zx_q809l_oai := @Q772.Poly.lo32_zx_q809l_oai

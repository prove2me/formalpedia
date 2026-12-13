-- Prove2me | solution 1 for Q794N.addf_z_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:17.75337+00:00
-- url     : https://prove2.me/submissions/37017972-d835-4a2e-b791-f5d79b03e59f

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439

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

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q794N.Epi5
/-!
# q794n: the 512-byte path's epilogue (`0x100ab38`) and the zero-extended `d8..d15` view

After `ldp d8..d15` the high halves of `v8..v15` are zero. `zx8 E` is `E` with those halves zeroed;
runs from `zx8 E` are runs from `E` (`reach_congr`), and its `Fin` gives `Fin'` for `E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

/-! ## The epilogue -/

/-! ## Flags and lanes -/

theorem addf_z_q809l_oai (a b : BitVec 64) : (AddWithCarry64 a b false).2.z = decide (a + b = 0#64) := by
  show ((AddWithCarry64 a b false).1 == 0#64) = _
  rw [addc64, beq_eq_decide]

end Q794N
end

theorem solution : type_of% @Q794N.addf_z_q809l_oai := @Q794N.addf_z_q809l_oai

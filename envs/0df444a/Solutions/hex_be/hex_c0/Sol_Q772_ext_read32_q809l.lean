-- Prove2me | solution 1 for Q772.ext_read32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:06.060394+00:00
-- url     : https://prove2.me/submissions/4f308799-2f2e-4511-ba41-fac73d6df791

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q772.CopyBase
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {d s : BitVec 64} {n : Nat} {M0 M : Memory} {C : Nat → Prop}

/-! ## Bytes of words -/

theorem ext_read32_q809l_oai (m : Memory) (a : BitVec 64) (i : Nat) (hi : i < 4) :
    (m.read32 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.read32
  rcases h with h | h | h | h <;> subst h <;>
    (simp (disch := omega) only [BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le]) <;>
    simp only [Nat.reduceMul, Nat.reduceSub, BitVec.extractLsb'_eq_self] <;> rfl

/-! ## Stores of loaded source bytes -/

end Q772
end

theorem solution : type_of% @Q772.ext_read32_q809l_oai := @Q772.ext_read32_q809l_oai

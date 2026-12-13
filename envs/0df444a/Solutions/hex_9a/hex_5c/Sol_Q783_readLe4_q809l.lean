-- Prove2me | solution 1 for Q783.readLe4_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:14.680063+00:00
-- url     : https://prove2.me/submissions/c7917999-de04-4920-aa8b-d1672d84a545

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q783.ChWrapLoop
/-!
# q783: the loop of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem append_toNat2 {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem read32_toNat2 (m : Memory) (a : BitVec 64) :
    (m.read32 a).toNat = (m.read8 (a + BitVec.ofNat 64 0)).toNat +
      256 * (m.read8 (a + BitVec.ofNat 64 1)).toNat + 65536 * (m.read8 (a + BitVec.ofNat 64 2)).toNat +
      16777216 * (m.read8 (a + BitVec.ofNat 64 3)).toNat := by
  unfold Mem.read32
  simp only [append_toNat2]
  omega

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem readLe4_q809l_oai (m : Memory) (a : BitVec 64) : readLe m a 4 = (m.read32 a).toNat := by
  rw [read32_toNat2]
  simp only [readLe]
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have e1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have e2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 1#64 + 1#64 + 1#64 = a + BitVec.ofNat 64 3 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [e0, e3, e2, e1]
  omega

end Q783
end

theorem solution : type_of% @Q783.readLe4_q809l_oai := @Q783.readLe4_q809l_oai

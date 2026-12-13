-- Prove2me | solution 1 for Q783.frame_stack_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:15.097805+00:00
-- url     : https://prove2.me/submissions/11ccd093-a473-44e2-ab91-4330b6383309

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_66.hex_c6.Thm_Q783_toNat_sub_add_q809l

section
-- module Solutions.Q809L.Q783.ChWrapInv
/-!
# q783: the invariant of `CRYPTO_chacha_20`'s frame between instructions and calls

`sp0` is the entry stack pointer, the frame is `[sp0 - 0x70, sp0)`: the key copy at `sp0 - 0x70`
(32 bytes), the counter block at `sp0 - 0x50` (16 bytes: the counter word, then the nonce copy at
`sp0 - 0x4c`), the saved registers at `sp0 - 0x40` (x29, x30, x24, x23, x22, x21, x20, x19).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

theorem toNat_sub' (x : BitVec 64) (c : Nat) (hc : c ≤ x.toNat) :
    (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
  have := toNat_sub_add_q809l x c 0 hc (Nat.zero_le _)
  rwa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at this

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapCall
/-!
# q783: one chunk, a call of `ChaCha20_ctr32_nohw` or `ChaCha20_ctr32_neon`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

/-- A frame byte. -/
theorem frame_stack_q809l_oai (F : Facts p sp0 E) {a : BitVec 64} (h1 : sp0.toNat - 0x70 ≤ a.toNat)
    (h2 : a.toNat < sp0.toNat) :
    stackBelow p.stackLo sp0 a ∧ ¬ stackBelow p.stackLo (sp0 - 0x70#64) a := by
  have := F.lo
  have e : (sp0 - 0x70#64).toNat = sp0.toNat - 0x70 := toNat_sub' sp0 0x70 (by omega)
  unfold stackBelow
  rw [e]
  omega

end Q783
end

theorem solution : type_of% @Q783.frame_stack_q809l_oai := @Q783.frame_stack_q809l_oai

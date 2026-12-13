-- Prove2me | solution 1 for Q783.toNat_sub_add_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:15.720904+00:00
-- url     : https://prove2.me/submissions/d9abe028-b8c6-4b61-9afa-d906ebb7012f

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q783.ChWrapInv
/-!
# q783: the invariant of `CRYPTO_chacha_20`'s frame between instructions and calls

`sp0` is the entry stack pointer, the frame is `[sp0 - 0x70, sp0)`: the key copy at `sp0 - 0x70`
(32 bytes), the counter block at `sp0 - 0x50` (16 bytes: the counter word, then the nonce copy at
`sp0 - 0x4c`), the saved registers at `sp0 - 0x40` (x29, x30, x24, x23, x22, x21, x20, x19).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q783

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

theorem toNat_sub_add_q809l_oai (x : BitVec 64) (c i : Nat) (hc : c ≤ x.toNat) (hi : i ≤ c) :
    (x - BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = x.toNat - c + i := by
  have := x.isLt
  have e : (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; exact hc), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

end Q783
end

theorem solution : type_of% @Q783.toNat_sub_add_q809l_oai := @Q783.toNat_sub_add_q809l_oai

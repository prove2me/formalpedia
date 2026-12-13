-- Prove2me | solution 1 for Q783.readBytes_congr_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:13.628532+00:00
-- url     : https://prove2.me/submissions/b9101d07-2f5e-4197-b138-fd6938f7d164

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q783.ChWrapFun
/-!
# q783: splitting ChaCha20 at a multiple of 64 bytes, and `readBytes`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

namespace Q783

theorem readBytes_congr_q809l_oai {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

end Q783
end

theorem solution : type_of% @Q783.readBytes_congr_q809l_oai := @Q783.readBytes_congr_q809l_oai

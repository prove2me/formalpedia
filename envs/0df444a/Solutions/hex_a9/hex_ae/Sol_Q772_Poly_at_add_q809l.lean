-- Prove2me | solution 1 for Q772.Poly.at_add_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:20.925749+00:00
-- url     : https://prove2.me/submissions/15cac836-7f1d-4429-befd-139dec9028db

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyMemW
/-!
# q772 Poly1305: reads over writes at offsets from one base, and word values
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

theorem at_add_q809l_oai (B : BitVec 64) (c d : Nat) : at_ B c + BitVec.ofNat 64 d = at_ B (c + d) := by
  unfold at_; rw [BitVec.ofNat_add, BitVec.add_assoc]

/-! ## Word values -/

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.at_add_q809l_oai := @Q772.Poly.at_add_q809l_oai

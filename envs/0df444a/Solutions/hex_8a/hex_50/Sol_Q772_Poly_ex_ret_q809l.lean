-- Prove2me | solution 1 for Q772.Poly.ex_ret_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:43.454873+00:00
-- url     : https://prove2.me/submissions/22d0eab1-e8c4-4a21-8c58-3b4e6460fcfe

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l

section
-- module Solutions.Q809L.Q772.PolyInit
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem ex_ret_q809l_oai (E : State) (V : Vw) (pc : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false) :
    execInstPure (.ret (.gpr n)) (mk E V pc) = mk E V (V.r n) := by
  exact congrArg (mk E V) (r64_q809l E V pc n h)

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.ex_ret_q809l_oai := @Q772.Poly.ex_ret_q809l_oai

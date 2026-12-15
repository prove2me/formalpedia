-- Prove2me | solution 1 for Q812Fr2.add_ofNat_add_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:19.058522+00:00
-- url     : https://prove2.me/submissions/c4326092-b3a0-4dfa-a6b8-ed3d2d6f92f0

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

section
-- module Solutions.Q837L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem add_ofNat_add_q837l_oai (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/


/-! ## User blocks -/


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

theorem solution : type_of% @Q812Fr2.add_ofNat_add_q837l_oai := @Q812Fr2.add_ofNat_add_q837l_oai

-- Prove2me | solution 1 for Q812Fr2.len_leBytes64_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:21.271316+00:00
-- url     : https://prove2.me/submissions/b32b2af2-816a-40e1-8f60-1e0cb3061484

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

section
-- module Solutions.Q837L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

/-! ## Geometry of groups -/


/-! ## User blocks -/


/-! ## Memory transfer -/

theorem len_leBytes64_q837l_oai (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

theorem solution : type_of% @Q812Fr2.len_leBytes64_q837l_oai := @Q812Fr2.len_leBytes64_q837l_oai

-- Prove2me | solution 1 for Q772.Wrote.isRw_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:31:02.011164+00:00
-- url     : https://prove2.me/submissions/873cb8e8-c5ee-4134-b9e9-fe8d5949751e

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l

section
-- module Solutions.Q837L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.isRw_q837l_oai {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr_q837l ⟨h.perm x, h.vm x⟩ hx


end Q772
end

theorem solution : type_of% @Q772.Wrote.isRw_q837l_oai := @Q772.Wrote.isRw_q837l_oai

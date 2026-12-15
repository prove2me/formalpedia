-- Prove2me | solution 1 for Q772.Wrote.mono_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:31:03.041252+00:00
-- url     : https://prove2.me/submissions/d60b3d9d-2afc-4f40-9943-c864be533afa

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_80.hex_40.Def_Q837L000

section
-- module Solutions.Q837L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.mono_q837l_oai {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩


end Q772
end

theorem solution : type_of% @Q772.Wrote.mono_q837l_oai := @Q772.Wrote.mono_q837l_oai

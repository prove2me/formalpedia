-- Prove2me | solution 1 for Scott1982.InfoSys.element_toApproxMap_approxMap_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:21:33.3926+00:00
-- url     : https://prove2.me/submissions/7caa794a-c87a-48c4-9137-7c7954a81bf3

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Theorems.hex_23.hex_05.Thm_Scott1982_InfoSys_mem_approxMap_toElement

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
open ApproximableMap
namespace Scott1982.InfoSys
theorem _root_.solution (f : ApproximableMap A B) :
    element_toApproxMap A B (approxMap_toElement A B f) = f := by
  refine ApproximableMap.ext fun u v => ?_
  constructor
  · rintro ⟨hu, hv, hp⟩
    exact (mem_approxMap_toElement A B f).1 hp
  · intro hrel
    exact ⟨f.rel_dom hrel, f.rel_cod hrel, (mem_approxMap_toElement A B f).2 hrel⟩
end Scott1982.InfoSys

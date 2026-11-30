-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.mem_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:12:01.465805+00:00
-- url     : https://prove2.me/submissions/74c413d3-fab3-48bb-9d75-77a9b1aa6785

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
open Scott1982.InfoSys.ApproximableMap
variable {A : InfoSys α} {B : InfoSys β}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A B) (x : A.Element) {Y : β} :
    Y ∈ (f.toElement x).carrier ↔ ∃ u : Finset α, ↑u ⊆ x.carrier ∧ f.rel u {Y} :=
  Iff.rfl
end Scott1982.InfoSys.ApproximableMap

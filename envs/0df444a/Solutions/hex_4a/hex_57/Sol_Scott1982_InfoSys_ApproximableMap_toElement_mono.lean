-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.toElement_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:13:19.369167+00:00
-- url     : https://prove2.me/submissions/7f4318e4-8d7e-4588-a9df-915cb3492ea9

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
theorem _root_.solution (f : ApproximableMap A B) {x y : A.Element} (hxy : x ≤ y) :
    f.toElement x ≤ f.toElement y := by
  intro Y ⟨u, hu, hrel⟩
  exact ⟨u, fun z hz => hxy (hu hz), hrel⟩
end Scott1982.InfoSys.ApproximableMap

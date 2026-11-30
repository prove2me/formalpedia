-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.idMap_botElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:13.208015+00:00
-- url     : https://prove2.me/submissions/4a4cd408-95a3-4b55-93e9-963f2a0243bc

import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_39.hex_0d.Def_Scott1982_Proposition74
import Theorems.hex_ba.hex_08.Thm_Scott1982_InfoSys_idMap_toElement


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution : (idMap A).toElement A.botElement = A.botElement :=
  idMap_toElement A A.botElement
end Scott1982.InfoSys.ApproximableMap

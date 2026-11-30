-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixElement_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:25.890792+00:00
-- url     : https://prove2.me/submissions/eb086cf7-9c83-43e6-9123-a1f35e1db0e8

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Theorems.hex_39.hex_e6.Thm_Scott1982_InfoSys_ApproximableMap_fixElement_le_of_pre_fixed
import Theorems.hex_b3.hex_77.Thm_Scott1982_InfoSys_ApproximableMap_toElement_fixElement_le
import Theorems.hex_4a.hex_57.Thm_Scott1982_InfoSys_ApproximableMap_toElement_mono


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A) :
    f.toElement (fixElement A f) = fixElement A f := by
  apply le_antisymm
  · exact toElement_fixElement_le A f
  · have hpre : f.toElement (f.toElement (fixElement A f)) ≤
        f.toElement (fixElement A f) :=
      toElement_mono f (toElement_fixElement_le A f)
    exact fixElement_le_of_pre_fixed A f (f.toElement (fixElement A f)) hpre
end Scott1982.InfoSys.ApproximableMap

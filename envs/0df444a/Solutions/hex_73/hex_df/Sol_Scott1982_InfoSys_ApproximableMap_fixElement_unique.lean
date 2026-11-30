-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixElement_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:25.505218+00:00
-- url     : https://prove2.me/submissions/9e703eb7-0aef-46be-a6a8-38a7390030b2

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Theorems.hex_39.hex_e6.Thm_Scott1982_InfoSys_ApproximableMap_fixElement_le_of_pre_fixed
import Theorems.hex_b3.hex_77.Thm_Scott1982_InfoSys_ApproximableMap_toElement_fixElement_le

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A) (φ : A.Element)
    (hfix : f.toElement φ ≤ φ)
    (hleast : ∀ x : A.Element, f.toElement x ≤ x → φ ≤ x) :
    φ = fixElement A f := by
  apply le_antisymm
  · exact hleast _ (toElement_fixElement_le A f)
  · exact fixElement_le_of_pre_fixed A f φ hfix
end Scott1982.InfoSys.ApproximableMap

-- Prove2me | solution 1 for Scott1982.InfoSys.familyInf_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:46.596541+00:00
-- url     : https://prove2.me/submissions/040f7d8b-1a4a-45d9-a0e7-763e46aa8e42

import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Theorems.hex_b6.hex_c5.Thm_Scott1982_InfoSys_familyInf_le
import Theorems.hex_26.hex_3b.Thm_Scott1982_InfoSys_le_familyInf
import Theorems.hex_9e.hex_7e.Thm_Scott1982_InfoSys_inf_le_left
import Theorems.hex_c0.hex_c7.Thm_Scott1982_InfoSys_inf_le_right
import Theorems.hex_20.hex_c8.Thm_Scott1982_InfoSys_le_inf


set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x y : sys.Element) :
    sys.familyInf ({x, y} : Set sys.Element) ⟨x, Set.mem_insert x {y}⟩ = sys.inf x y := by
  refine le_antisymm ?_ ?_
  · exact sys.le_inf
      (sys.familyInf_le _ _ (Set.mem_insert x {y}))
      (sys.familyInf_le _ _ (Set.mem_insert_of_mem _ rfl))
  · apply sys.le_familyInf
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hy
    · exact sys.inf_le_left _ _
    · have : z = y := hy
      subst this
      exact sys.inf_le_right _ _
end Scott1982.InfoSys

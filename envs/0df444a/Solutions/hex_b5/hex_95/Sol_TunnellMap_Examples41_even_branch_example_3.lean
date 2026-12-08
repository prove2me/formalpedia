-- Prove2me | solution 3 for TunnellMap.Examples41.even_branch_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:52.000994+00:00
-- url     : https://prove2.me/submissions/762105b2-03ac-4224-9bf6-044638ced273

import Definitions.hex_55.hex_57.Def_TunnellMap_ControlCost
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_4a.hex_25.Def_TunnellMap_PureCoordinates
import Definitions.hex_33.hex_a6.Def_TunnellMap_ResidualDeferredAcceptance
import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000
theorem solution :
    (evenEquiv 41 evenSource41).1 = ⟨2, -1, 1⟩ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evenEquiv; try unfold evenSource41; first | rfl | ring | abel | norm_num | simp_all | grind)

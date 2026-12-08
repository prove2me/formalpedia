-- Prove2me | solution 3 for TunnellMap.signActB_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:51.798199+00:00
-- url     : https://prove2.me/submissions/5086ba11-c243-4e3e-8d35-08b97c540bbe

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
theorem solution (x : BResidual n) :
    signActB (-1) x = negBResidual x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold signActB; try unfold negBResidual; first | rfl | simp_all | ring | omega | grind | aesop)

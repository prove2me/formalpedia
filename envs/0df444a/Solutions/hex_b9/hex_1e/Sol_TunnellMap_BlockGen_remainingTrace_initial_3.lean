-- Prove2me | solution 3 for TunnellMap.BlockGen.remainingTrace_initial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:28.134836+00:00
-- url     : https://prove2.me/submissions/a3b96d06-d116-4b84-a460-bcc2a1dd61c1

import Definitions.hex_20.hex_a3.Def_TunnellMap_OrderedGenerator
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_a1.hex_07.Def_TunnellMap_BlockGenerator
set_option autoImplicit true
open TunnellMap
open TunnellMap.BlockGen
open OrderedGenerator
variable {n : ℤ} {p : Triple}
theorem solution (s : BResidual n)
    (F : OrthogonalFrame (tau (residualSourceLift s))) :
    remainingTrace s F GenState.initial = fullTrace s F := by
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
  | (try unfold remainingTrace; try unfold GenState.initial; try unfold fullTrace; first | rfl | ring | abel | norm_num | simp_all | grind)

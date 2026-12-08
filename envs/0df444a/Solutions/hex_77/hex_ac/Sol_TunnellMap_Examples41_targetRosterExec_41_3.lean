-- Prove2me | solution 3 for TunnellMap.Examples41.targetRosterExec_41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:19.487225+00:00
-- url     : https://prove2.me/submissions/6cf743af-3368-41e4-a0ea-6a66b5b8fb3f

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
theorem solution : targetRosterExec 41 = [t1, t2, t3, t4] := by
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
  | (try unfold targetRosterExec; first | rfl | ring | abel | norm_num | simp_all | grind)

-- Prove2me | solution 3 for O3.ogmgState_previousV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:50.241585+00:00
-- url     : https://prove2.me/submissions/01859e48-8d3d-4cae-bea8-eae2f59b03f6

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3
theorem solution (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgState cfg (i + 1)).previousV = ogmgV cfg i := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ogmgState; try unfold cfg; try unfold previousV; first | rfl | omega | ring | norm_num | simp_all | grind)

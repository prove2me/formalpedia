-- Prove2me | solution 2 for O3.ogmgState_previousV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:56.401788+00:00
-- url     : https://prove2.me/submissions/da6a82c7-db62-4d9d-a167-a9ccb0f46eac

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

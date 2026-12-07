-- Prove2me | solution 2 for BN.continuous_gram_shiftBy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:53:29.964273+00:00
-- url     : https://prove2.me/submissions/dd3b46fa-d90f-4f38-aa07-e0291a9f0b26

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000
theorem solution (z : n → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    Continuous fun ε : ℝ => gram (fun i => z i + ε • w) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

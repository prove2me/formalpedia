-- Prove2me | solution 2 for BN.permIdx_z0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:16.594465+00:00
-- url     : https://prove2.me/submissions/3f3bd9db-b2bd-45ae-b795-d4533e730137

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
theorem solution {k p : ℕ} (σ : Equiv.Perm (Fin k)) :
    permIdx (p := p) σ idxZ0 = idxZ0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

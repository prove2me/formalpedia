-- Prove2me | solution 2 for BKAR.Forest.interpWithFill_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:05:45.000683+00:00
-- url     : https://prove2.me/submissions/e34fa10d-8d75-4de4-a429-24110f2bb4da

import Mathlib.Data.Real.Basic
import Definitions.hex_35.hex_8b.Def_BKAR_Forest
import Definitions.hex_a2.hex_5d.Def_BKAR_Interpolation
set_option autoImplicit false
open BKAR
variable {V : Type*} [DecidableEq V]
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution (F : Forest V) (u : F.EdgeParam → ℝ) :
    F.interpWithFill u 0 = F.standardInterp u := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

-- Prove2me | solution 2 for Nikodym.Params.D_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:02:58.835481+00:00
-- url     : https://prove2.me/submissions/f0ab941a-4012-4ce9-93c9-cdc3722c2a46

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
theorem solution : D n q 1 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

-- Prove2me | solution 2 for FD1D.harmonicPotential_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:31:07.155643+00:00
-- url     : https://prove2.me/submissions/c82c6941-420b-420a-be91-6b16ec96c22f

import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Definitions.hex_a9.hex_81.Def_FD1D_Drift
set_option autoImplicit true
open FD1D
noncomputable section
theorem solution (a : ℝ) :
    harmonicPotential a 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega

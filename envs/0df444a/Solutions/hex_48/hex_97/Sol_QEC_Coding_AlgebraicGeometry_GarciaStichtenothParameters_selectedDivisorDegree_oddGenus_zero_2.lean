-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters.selectedDivisorDegree_oddGenus_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:34.716498+00:00
-- url     : https://prove2.me/submissions/151ba650-0e11-4c02-9db2-0561623a7b0b

import Mathlib
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
theorem solution : selectedDivisorDegree (oddGenus 0) = 147172 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

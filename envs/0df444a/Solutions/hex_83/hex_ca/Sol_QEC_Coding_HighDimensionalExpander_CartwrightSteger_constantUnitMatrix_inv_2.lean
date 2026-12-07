-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantUnitMatrix_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:11.544128+00:00
-- url     : https://prove2.me/submissions/ea1c3759-5105-4914-b8e0-eac9577aa65c

import Definitions.hex_f7.hex_8f.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingStabilizer
import Definitions.hex_f1.hex_88.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_InfinityAction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem solution
    (P : BasePrime) (r : Rank) (u : (ConstantExtension P r)ˣ) :
    (constantUnitMatrix P r u)⁻¹ = constantUnitMatrix P r u⁻¹ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

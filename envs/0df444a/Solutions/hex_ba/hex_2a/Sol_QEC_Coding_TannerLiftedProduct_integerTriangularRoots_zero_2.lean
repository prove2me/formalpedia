-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.integerTriangularRoots_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:56.857981+00:00
-- url     : https://prove2.me/submissions/348647c0-4f56-4e01-8ac3-5c09a263ee5b

import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Definitions.hex_03.hex_9e.Def_QEC_Coding_ExpanderCodes_JacobiThetaSeries
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries
theorem solution :
    integerTriangularRoots 0 = {-1, 0} := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

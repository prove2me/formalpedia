-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.skewLaurentCyclicLaurentCoordinate_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:08.944032+00:00
-- url     : https://prove2.me/submissions/cc03568a-be67-4a1b-b1a1-466cf0083a18

import Definitions.hex_17.hex_37.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_LaurentEvaluation
import Definitions.hex_9f.hex_b9.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Integral_SkewResidueCoordinates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem solution
    (P : BasePrime) (r : Rank)
    (p : Fin r.matrixRank × Fin r.matrixRank) :
    skewLaurentCyclicLaurentCoordinate P r 0 p = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.cyclicAlgebraRegularNorm_eq_reducedNormValue_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T16:28:47.145947+00:00
-- url     : https://prove2.me/submissions/744567e0-123a-4794-b8b2-55670b36f26b

import Definitions.hex_96.hex_cd.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Norm_GlobalNormOneBridge
import Definitions.hex_d6.hex_85.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_SplittingFieldDescent
import Definitions.hex_1e.hex_51.Def_QEC_Coding_HighDimensionalExpander_Algebra_MatrixAlgebraNorm
import Mathlib.Algebra.Polynomial.Roots
import Definitions.hex_c3.hex_4b.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Norm_IntrinsicNorm
import Theorems.hex_9d.hex_f3.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_map_cyclicAlgebraRegularNorm_eq_splittingDet_pow

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped Polynomial
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank) (x : CyclicAlgebra P r) :
    cyclicAlgebraRegularNorm P r x =
      cyclicAlgebraReducedNormValue P r x ^ r.matrixRank := by
  apply (functionFieldEmbedding P r).injective
  rw [map_pow, functionFieldEmbedding_cyclicAlgebraReducedNormValue]
  exact map_cyclicAlgebraRegularNorm_eq_splittingDet_pow P r x
end QEC.Coding.HighDimensionalExpander.CartwrightSteger

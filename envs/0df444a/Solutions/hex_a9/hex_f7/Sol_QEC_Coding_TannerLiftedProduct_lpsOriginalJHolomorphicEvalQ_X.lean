-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalJHolomorphicEvalQ_X
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T02:32:41.56264+00:00
-- url     : https://prove2.me/submissions/a79f0f25-913e-47d7-b634-85356d2bcf81

import Definitions.hex_54.hex_57.Def_QEC_Coding_ExpanderCodes_LPSOriginalFullFieldLevelPullback
import Definitions.hex_5a.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalModularEquation
import Definitions.hex_c1.hex_05.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalFunctionField
import Definitions.hex_d5.hex_b8.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeFunctionFieldDegree
import Definitions.hex_00.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModularEquation
import Definitions.hex_b0.hex_74.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalLevelInclusion
import Theorems.hex_2f.hex_e5.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJHolomorphicEvalQ_apply


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    lpsOriginalJHolomorphicEvalQ Polynomial.X = lpsOriginalJHolomorphic := by
  apply Subtype.ext
  funext τ
  rw [lpsOriginalJHolomorphicEvalQ_apply, Polynomial.eval₂_X]
  rfl
end QEC.Coding.TannerLiftedProduct

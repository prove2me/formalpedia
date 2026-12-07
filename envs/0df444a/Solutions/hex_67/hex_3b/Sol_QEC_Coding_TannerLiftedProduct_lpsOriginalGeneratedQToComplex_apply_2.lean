-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalGeneratedQToComplex_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:45.065483+00:00
-- url     : https://prove2.me/submissions/49e44a9c-b630-4c71-8436-399e20c831e6

import Definitions.hex_8d.hex_e6.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactMeromorphicFunctionField
import Definitions.hex_f5.hex_10.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModelFunctionField
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_3b.hex_0c.Def_QEC_Coding_ExpanderCodes_LPSOriginalArithmeticFunctionFieldComparison
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped TensorProduct
noncomputable section
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_6e81b77173_97
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_6e81b77173_99
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_6e81b77173_101
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_6e81b77173_103
theorem solution (N : ℕ) (hN : 0 < N)
    (x : lpsOriginalGeneratedFunctionFieldQ N hN) :
    (lpsOriginalGeneratedQToComplex N hN x).val = x.val := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)

-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalJN_generated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:26.646734+00:00
-- url     : https://prove2.me/submissions/f8f52352-bfd1-4339-ad9c-f986a820b5a4

import Definitions.hex_0a.hex_39.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeIntegralHeckeRelation
import Definitions.hex_c5.hex_1b.Def_QEC_Coding_ExpanderCodes_LPSOriginalGaussSpecialFiber
import Definitions.hex_9d.hex_37.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegralDualRelation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
theorem solution
    (N : ℕ) [NeZero N] (hN : 0 < N) :
    let := lpsOriginalJFractionEmbeddingQ.toAlgebra
    (lpsOriginalIntegerNormalJN N hN).val = lpsOriginalRationalJNElement N hN := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

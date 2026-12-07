-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.constantCoeff_rationalBilateralTriangularSeries
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:35.512534+00:00
-- url     : https://prove2.me/submissions/f9bf9a03-62cc-436d-a5a4-ebe8052c8e79

import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Definitions.hex_03.hex_9e.Def_QEC_Coding_ExpanderCodes_JacobiThetaSeries
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries
theorem solution :
    PowerSeries.constantCoeff rationalBilateralTriangularSeries = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

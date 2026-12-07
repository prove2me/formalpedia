-- Prove2me | solution 2 for QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderVertex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:02:25.066041+00:00
-- url     : https://prove2.me/submissions/e58e00a6-b213-449c-95d8-06bc0dff7468

import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26TannerLocalRegularity
open Module
open BDL26FiniteAlternatingCore
open BDL26FiniteTannerSquare
universe u
theorem solution :
    Fintype.card (QDoubleCylinderVertex baseTannerSquarePresentation
      (0 : BaseQubit) scaleFive) = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

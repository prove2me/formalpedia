-- Prove2me | solution 2 for QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:43.104146+00:00
-- url     : https://prove2.me/submissions/2e3318d4-bf5c-4448-b164-295439c59eaf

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
    Fintype.card (QDoubleCylinderEdge baseTannerSquarePresentation
      (4 : BaseQubit) scaleFive) = 10 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

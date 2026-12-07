-- Prove2me | solution 2 for QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:28.209484+00:00
-- url     : https://prove2.me/submissions/47fc4224-86c7-4a52-ab6b-5c8f71107476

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
    Fintype.card (QStarEdge baseTannerSquarePresentation (0 : BaseQubit)) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

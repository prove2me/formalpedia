-- Prove2me | solution 1 for QEC.Coding.BDL26LevelTwoCode.levelTwoQ_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T21:57:46.192564+00:00
-- url     : https://prove2.me/submissions/5e4f587b-80f2-4e2b-8bd0-813f117fe809

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_2a.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoCode
import Theorems.hex_3e.hex_22.Thm_QEC_Coding_BDL26LevelTwoCode_rzPresentationQ_card

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoCode
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26DecodingGraph BDL26QuantitativeBounds
open scoped BigOperators
namespace QEC.Coding.BDL26LevelTwoCode
theorem _root_.solution (S : OddScale) :
    Fintype.card (levelTwoPresentation S).Q =
      (∑ z : (levelOnePresentation S).Z,
        Fintype.card (ZDoubleCylinderEdge (levelOnePresentation S) z S)) +
      (∑ q : (levelOnePresentation S).Q,
        Fintype.card (QDoubleCylinderVertex (transposePresentation (levelOnePresentation S)) q S)) := by
  exact rzPresentationQ_card (levelOnePresentation S)
    (rxState S baseState).admissible.toTannerSquareAdmissible S
end QEC.Coding.BDL26LevelTwoCode

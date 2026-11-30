-- Prove2me | solution 1 for QEC.Coding.BDL26XLocalConnectingWeight.verticalZ_image_vertical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T00:10:57.373879+00:00
-- url     : https://prove2.me/submissions/2e380c9d-4687-41fc-aa62-ffd8e1d7edb3

import Definitions.hex_ad.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RXLocalReplacement
import Definitions.hex_a6.hex_8c.Def_QEC_Coding_FiniteAlternatingConstruction_XLocalWeightParity
import Definitions.hex_a2.hex_c5.Def_QEC_Coding_FiniteAlternatingConstruction_XLocalConnectingWeight

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26XLocalConnectingWeight
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26XLocalWeightParity
open scoped BigOperators Classical
namespace QEC.Coding.BDL26XLocalConnectingWeight
theorem _root_.solution
    (P : TannerSquarePresentation) (A : TannerSquareAdmissible P)
    (x : P.X) (S : OddScale) (q : Neighbor P x)
    (e : QStarEdge P q.val) :
    verticalZ P x S (outputEdge P A x S ⟨q, Sum.inr e⟩) = some e.val := rfl
end QEC.Coding.BDL26XLocalConnectingWeight

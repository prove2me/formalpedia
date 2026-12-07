-- Prove2me | solution 2 for QEC.Coding.BDL26DecodingGraph.root_neighborhood
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:07.810558+00:00
-- url     : https://prove2.me/submissions/a2972e70-d3f3-4c43-8af3-87e52be21e00

import Definitions.hex_ad.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RXLocalReplacement
import Definitions.hex_ff.hex_4c.Def_QEC_Coding_FiniteAlternatingConstruction_RZLocalReplacement
import Definitions.hex_3a.hex_7a.Def_QEC_Coding_FourDimensionalToricCode_Decoder_DirectedDistance
import Definitions.hex_06.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_DecodingGraph
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26DecodingGraph
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement
open MultiscaleDecoder
theorem solution (radius : Nat) :
    LocalRegion.directedNeighborhood rootLevel.graph () radius = {()} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

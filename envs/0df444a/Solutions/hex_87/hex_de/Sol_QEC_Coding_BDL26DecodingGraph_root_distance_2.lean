-- Prove2me | solution 2 for QEC.Coding.BDL26DecodingGraph.root_distance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:07.608637+00:00
-- url     : https://prove2.me/submissions/a3eedd2e-2b10-40e8-a714-18186f4ed492

import Definitions.hex_ad.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RXLocalReplacement
import Definitions.hex_ff.hex_4c.Def_QEC_Coding_FiniteAlternatingConstruction_RZLocalReplacement
import Definitions.hex_3a.hex_7a.Def_QEC_Coding_FourDimensionalToricCode_Decoder_DirectedDistance
import Definitions.hex_06.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_DecodingGraph
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26DecodingGraph
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement
open MultiscaleDecoder
theorem solution : rootLevel.graph.distance () () = (0 : WithTop Nat) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

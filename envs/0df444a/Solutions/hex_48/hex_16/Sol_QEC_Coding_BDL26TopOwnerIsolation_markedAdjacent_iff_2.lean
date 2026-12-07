-- Prove2me | solution 2 for QEC.Coding.BDL26TopOwnerIsolation.markedAdjacent_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:08:41.634052+00:00
-- url     : https://prove2.me/submissions/9ceb12c6-ce63-4ec6-aeb0-9b188a0631ef

import Definitions.hex_06.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_DecodingGraph
import Definitions.hex_7e.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_TopOwnerIsolation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26TopOwnerIsolation
open BDL26FiniteTannerSquare BDL26DecodingGraph MultiscaleDecoder
open scoped Classical
theorem solution (M : Finset Node)
    (u v : {w : Node // w ∈ M}) :
    markedAdjacent M u v ↔ graph.adjacent u.val v.val := by 
  exact Iff.rfl

-- Prove2me | solution 2 for QEC.Coding.BDL26RandomPerturbation.triangleSupport_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:31.536894+00:00
-- url     : https://prove2.me/submissions/facc74c3-790d-46e7-9732-8c123f0b74a6

import Definitions.hex_93.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValence
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
import Definitions.hex_6e.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_Incidence
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open BDL26FiniteTannerSquare BDL26BoundedValence BDL26ReplacementEmbedding
theorem solution (P : TannerSquarePresentation) (t : Triangle P) :
    (triangleSupport P t).card = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

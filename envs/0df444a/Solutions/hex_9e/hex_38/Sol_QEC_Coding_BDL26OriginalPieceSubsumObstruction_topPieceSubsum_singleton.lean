-- Prove2me | solution 1 for QEC.Coding.BDL26OriginalPieceSubsumObstruction.topPieceSubsum_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T03:30:27.869009+00:00
-- url     : https://prove2.me/submissions/7f4889ef-27a9-44e3-b25b-83493bca7014

import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_6e.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformComponentMask
import Definitions.hex_cd.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_Consistency
import Definitions.hex_75.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_OriginalPieceSubsumObstruction
import Theorems.hex_d5.hex_cf.Thm_QEC_Coding_BDL26OriginalPieceSubsumObstruction_outputPieceSubsum_singleton

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26OriginalPieceSubsumObstruction
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks BDL26UniformHistoryObstruction MultiscaleDecoder
open scoped Classical BigOperators
namespace QEC.Coding.BDL26OriginalPieceSubsumObstruction
theorem _root_.solution (S : OddScale) (j : Nat)
    (a : Fin (topOutput S j).localComponents.length) :
    topPieceSubsum S j {a} = (topOutput S j).componentAt a :=
  outputPieceSubsum_singleton S _ _ _ a
end QEC.Coding.BDL26OriginalPieceSubsumObstruction

-- Prove2me | solution 3 for QEC.Coding.BDL26OriginalPieceSubsumObstruction.topPieceSubsum_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:47:23.274682+00:00
-- url     : https://prove2.me/submissions/c871fbd2-563f-4da1-a70b-1bfb20091437

import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_6e.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformComponentMask
import Definitions.hex_cd.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_Consistency
import Definitions.hex_75.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_OriginalPieceSubsumObstruction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26OriginalPieceSubsumObstruction
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks BDL26UniformHistoryObstruction MultiscaleDecoder
open scoped Classical BigOperators
theorem solution (S : OddScale) (j : Nat) :
    topPieceSubsum S j ∅ = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold topPieceSubsum; first | rfl | simp_all | ring | omega | grind | aesop)

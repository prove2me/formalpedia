-- Prove2me | solution 3 for QEC.Coding.BDL26OwnerIncidenceMasks.witnessTopOwner_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:19.032525+00:00
-- url     : https://prove2.me/submissions/51b3a6de-4737-44b7-8c18-50343bcbb697

import Definitions.hex_d7.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_History
import Definitions.hex_1b.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerParentObstruction
import Definitions.hex_7e.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_TopOwnerIsolation
import Definitions.hex_3e.hex_cb.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_HistoryWitness
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26OwnerIncidenceMasks
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerParentObstruction BDL26ReplacementSupport
open MultiscaleDecoder
open scoped Classical
theorem solution (p : FamilyZ scaleFive 4 (4 : LevelIndex 4)) :
    witnessTopOwner p = Vertex.z p.1 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold witnessTopOwner; try unfold Vertex.z; first | rfl | ring | abel | norm_num | simp_all | grind)

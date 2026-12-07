-- Prove2me | solution 2 for QEC.Coding.BDL26OwnerIncidenceMasks.witnessTopOwner_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:51.410484+00:00
-- url     : https://prove2.me/submissions/49f3dbf6-89ab-4be4-b6d5-3af1f67a89a2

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

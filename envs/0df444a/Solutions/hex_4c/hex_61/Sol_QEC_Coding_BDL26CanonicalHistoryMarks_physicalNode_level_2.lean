-- Prove2me | solution 2 for QEC.Coding.BDL26CanonicalHistoryMarks.physicalNode_level
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:44:03.869297+00:00
-- url     : https://prove2.me/submissions/57fef37a-0d68-426c-a70b-45ac895bafba

import Definitions.hex_71.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_PhysicalMarks
import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26CanonicalHistoryMarks
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks MultiscaleDecoder
open scoped Classical
variable (S : OddScale) (n : Nat) (sigma : Input S n)
theorem solution (i : LevelIndex n) (v : GraphVertex S (i.val + 2)) :
    (physicalNode S n i v).1.val = i.val + 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

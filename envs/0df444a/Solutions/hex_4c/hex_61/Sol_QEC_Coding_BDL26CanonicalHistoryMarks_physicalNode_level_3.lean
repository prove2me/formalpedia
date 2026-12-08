-- Prove2me | solution 3 for QEC.Coding.BDL26CanonicalHistoryMarks.physicalNode_level
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:11.711707+00:00
-- url     : https://prove2.me/submissions/2d439d41-2793-400e-97c2-42953e6c21b3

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
  | (try unfold physicalNode; try unfold val; try unfold i.val; first | rfl | ring | abel | norm_num | simp_all | grind)

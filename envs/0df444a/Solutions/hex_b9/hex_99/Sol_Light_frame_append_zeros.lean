-- Prove2me | solution 1 for Light.frame_append_zeros
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:30:43.396148+00:00
-- url     : https://prove2.me/submissions/3a1bb479-79e8-4e33-b6df-67c6f23869c5

module
public import Definitions.hex_85.hex_6a.Def_Submission_ThreeSumApsp_Lang_Assigns
public import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
public import Definitions.hex_fb.hex_8c.Def_Submission_ThreeSumApsp_Lang_Frames
public import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
attribute [local simp] Light.toNat_natCast_add_natCast



set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
namespace Light
theorem _root_.solution (l : List ℤ) (n : ℕ) : frame (l ++ List.replicate n 0) = frame l := by
  funext y
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
  split_ifs with h1 h2
  · rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
end Light

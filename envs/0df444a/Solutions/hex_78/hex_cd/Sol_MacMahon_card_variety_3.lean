-- Prove2me | solution 3 for MacMahon.card_variety
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:31.420055+00:00
-- url     : https://prove2.me/submissions/4a156238-7892-455f-95bf-bf368a092e1c

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
theorem solution : Fintype.card Variety = 30 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold Variety; first | rfl | omega | ring | norm_num | simp_all | grind)

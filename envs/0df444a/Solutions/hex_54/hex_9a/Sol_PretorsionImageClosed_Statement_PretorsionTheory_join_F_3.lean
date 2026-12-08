-- Prove2me | solution 3 for PretorsionImageClosed.Statement.PretorsionTheory.join_F
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:18.001101+00:00
-- url     : https://prove2.me/submissions/5ebaaef2-3967-4602-83b9-ff2fd1a03871

module
public import Definitions.hex_88.hex_9f.Def_PretorsionImageClosed_Pretorsion_Partners
public import Definitions.hex_e6.hex_f7.Def_PretorsionImageClosed_Pretorsion_Duality
public import Definitions.hex_52.hex_f8.Def_PretorsionImageClosed_Pretorsion_Lattice
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed PretorsionImageClosed.Statement
open CategoryTheory Limits Subcategory
variable {C : Type*} [Category C] [Abelian C]
variable [HasLength C]
open PretorsionImageClosed.Statement.PretorsionTheory
theorem solution (S : Set (PretorsionTheory C)) : (join S).F = (meetT (PretorsionTheory.op '' S)).unop := by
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
  | (try unfold join; try unfold meetT; try unfold PretorsionTheory.op; first | rfl | ring | abel | norm_num | simp_all | grind)

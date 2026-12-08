-- Prove2me | solution 3 for PretorsionImageClosed.Statement.PretorsionTheory.op_unop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:10.708506+00:00
-- url     : https://prove2.me/submissions/10e3647f-c363-475d-8517-754700f02fb3

module
public import Definitions.hex_10.hex_d4.Def_PretorsionImageClosed_Pretorsion_Basic
public import Definitions.hex_18.hex_71.Def_PretorsionImageClosed_Length_Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Definitions.hex_e6.hex_f7.Def_PretorsionImageClosed_Pretorsion_Duality
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Opposite
open PretorsionImageClosed.Statement
variable {C : Type*} [Category C] [Abelian C]
theorem solution (P : PretorsionTheory Cᵒᵖ) : P.unop.op = P := by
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
  | (try unfold P.unop.op; first | rfl | ring | abel | norm_num | simp_all | grind)

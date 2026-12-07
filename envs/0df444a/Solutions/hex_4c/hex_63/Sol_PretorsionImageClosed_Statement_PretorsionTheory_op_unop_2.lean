-- Prove2me | solution 2 for PretorsionImageClosed.Statement.PretorsionTheory.op_unop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:07.38308+00:00
-- url     : https://prove2.me/submissions/e3227aa3-4273-4206-b0a0-a8b5600f8acc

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

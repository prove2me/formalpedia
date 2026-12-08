-- Prove2me | solution 3 for PretorsionImageClosed.Statement.Subcategory.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:21.600739+00:00
-- url     : https://prove2.me/submissions/0db1f6e9-a79e-4e1a-aa9f-ae478b1455fa

module
public import Definitions.hex_7a.hex_fd.Def_PretorsionImageClosed_Statement
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Definitions.hex_f1.hex_61.Def_PretorsionImageClosed_Subcategories_Basic
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Statement ZeroObject
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
open PretorsionImageClosed.Statement PretorsionImageClosed.Statement.Subcategory
variable (Z : Subcategory C)
theorem solution {Z Z' : Subcategory C} : Z ≤ Z' ↔ Z.prop ≤ Z'.prop := by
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
  | (try unfold Z.prop; try unfold Z'.prop; first | rfl | simp_all | ring | omega | grind | aesop)

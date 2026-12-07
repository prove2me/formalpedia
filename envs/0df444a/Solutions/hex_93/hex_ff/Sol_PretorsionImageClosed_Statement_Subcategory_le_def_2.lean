-- Prove2me | solution 2 for PretorsionImageClosed.Statement.Subcategory.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:19.717589+00:00
-- url     : https://prove2.me/submissions/a832c85e-a469-42d4-86cb-bffe8c9bd80c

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

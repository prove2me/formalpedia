-- Prove2me | solution 1 for PretorsionImageClosed.Statement.Subcategory.prop_biprod_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T01:15:15.372777+00:00
-- url     : https://prove2.me/submissions/e694c714-03e1-4eb5-8453-57ee842705ee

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
namespace PretorsionImageClosed.Statement.Subcategory
theorem _root_.solution {X Y : C} (h : Z.prop (X ⊞ Y)) : Z.prop Y :=
  Z.prop_of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ h
end PretorsionImageClosed.Statement.Subcategory

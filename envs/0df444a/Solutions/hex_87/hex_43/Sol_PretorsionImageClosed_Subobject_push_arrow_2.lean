-- Prove2me | solution 2 for PretorsionImageClosed.Subobject.push_arrow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:00:36.198768+00:00
-- url     : https://prove2.me/submissions/928a59c9-0f46-4d5c-a6da-960a2d6dedf6

module
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Definitions.hex_bd.hex_b3.Def_PretorsionImageClosed_Subobjects_Preimage
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
variable {C : Type*} [Category C] [Abelian C]
variable {C : Type*} [Category C] [Abelian C] {X : C} (S : Subobject X) (K : Subobject (S : C))
theorem solution :
    (Subobject.push S K).arrow = (Subobject.underlyingIso (K.arrow ≫ S.arrow)).hom ≫ K.arrow ≫ S.arrow := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

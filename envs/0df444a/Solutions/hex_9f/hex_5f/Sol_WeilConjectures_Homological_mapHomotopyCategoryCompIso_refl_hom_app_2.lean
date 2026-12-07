-- Prove2me | solution 2 for WeilConjectures.Homological.mapHomotopyCategoryCompIso_refl_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:25:40.493005+00:00
-- url     : https://prove2.me/submissions/576fb88e-0685-4d00-870c-444fc322bf20

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
theorem solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (X : HomotopyCategory A (.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ L)) (.up ℤ)).hom.app X = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for WeilConjectures.Homological.mapHomotopyCategoryPlusCompIso_refl_inv_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:05:45.754579+00:00
-- url     : https://prove2.me/submissions/6a00374c-21dd-44e2-b7b0-29c8e6d99804

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
theorem solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (K : HomotopyCategory.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L))).inv.app K = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

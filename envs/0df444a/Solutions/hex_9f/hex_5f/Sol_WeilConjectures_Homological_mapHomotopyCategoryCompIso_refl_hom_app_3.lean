-- Prove2me | solution 3 for WeilConjectures.Homological.mapHomotopyCategoryCompIso_refl_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:02.095061+00:00
-- url     : https://prove2.me/submissions/32ed207c-56f1-48a0-842f-fb51525ad2a0

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
theorem solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (X : HomotopyCategory A (.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ L)) (.up ℤ)).hom.app X = 𝟙 _ := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop

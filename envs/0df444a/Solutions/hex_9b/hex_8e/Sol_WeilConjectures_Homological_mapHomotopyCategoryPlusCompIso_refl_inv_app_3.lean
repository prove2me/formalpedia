-- Prove2me | solution 3 for WeilConjectures.Homological.mapHomotopyCategoryPlusCompIso_refl_inv_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:49.967076+00:00
-- url     : https://prove2.me/submissions/fd5de3c2-b6ac-4af2-ae29-99c0065a49dd

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
theorem solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (K : HomotopyCategory.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L))).inv.app K = 𝟙 _ := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop

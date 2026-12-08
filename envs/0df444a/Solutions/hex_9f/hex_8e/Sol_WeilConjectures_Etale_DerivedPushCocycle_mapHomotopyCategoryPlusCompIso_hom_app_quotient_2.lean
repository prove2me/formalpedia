-- Prove2me | solution 2 for WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusCompIso_hom_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:29:26.258069+00:00
-- url     : https://prove2.me/submissions/6d166129-d701-4b0f-9f00-20ffe5730635

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
theorem solution {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
    (e : F ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso e).hom.app ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient C).map
        (X := G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj L))
        (Y := H.mapCochainComplexPlus.obj L) (ObjectProperty.homMk
          ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom.app L.obj)) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop

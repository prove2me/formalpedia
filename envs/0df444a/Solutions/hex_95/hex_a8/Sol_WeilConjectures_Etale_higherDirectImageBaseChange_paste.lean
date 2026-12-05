-- Prove2me | solution 1 for WeilConjectures.Etale.higherDirectImageBaseChange_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:42.9134+00:00
-- url     : https://prove2.me/submissions/e340c863-5a9d-4fa5-8c30-4adc5fbe66e0

import Mathlib
import Definitions.hex_e4.hex_e0.Def_WeilConjectures_TraceFormula_ProjBCHomology
import Theorems.hex_74.hex_72.Thm_WeilConjectures_Etale_RScri_toPush_paste

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherDirectImageBaseChange_paste`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

variable {X X' X'' Y Y' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

section
variable {A B C : Scheme.{0}} (p : A ⟶ B) (q : B ⟶ C)

theorem unit_pullbackComp (c : SmallEtaleAbelianSheaf C) :
    (smallEtalePullbackPushforwardAdjunction q).unit.app c ≫
      (smallEtalePushforward q).map ((smallEtalePullbackPushforwardAdjunction p).unit.app
        ((smallEtalePullback q).obj c)) ≫
      (smallEtalePushforwardComp p q).hom.app _ =
    (smallEtalePullbackPushforwardAdjunction (p ≫ q)).unit.app c ≫
      (smallEtalePushforward (p ≫ q)).map ((smallEtalePullbackComp p q).hom.app c) := by
  have k := unit_conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
    (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
    (smallEtalePullbackComp p q).hom c
  have e : conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
      (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
      (smallEtalePullbackComp p q).hom = (smallEtalePushforwardComp p q).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  rw [e, Adjunction.comp_unit_app, Category.assoc] at k
  exact k
end

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale.RScri

open WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y X' Y' X'' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

section AbsAdj
variable {C D E : Type*} [Category C] [Category D] [Category E]
  {L₂ : C ⥤ D} {R₂ : D ⥤ C} {L₁ : D ⥤ E} {R₁ : E ⥤ D} {L₁₂ : C ⥤ E} {R₁₂ : E ⥤ C}
  (a₂ : L₂ ⊣ R₂) (a₁ : L₁ ⊣ R₁) (a₁₂ : L₁₂ ⊣ R₁₂) (cL : L₁₂ ≅ L₂ ⋙ L₁) (pc : R₁ ⋙ R₂ ≅ R₁₂)

theorem adj_chain
    (hunit : ∀ c : C, a₂.unit.app c ≫ R₂.map (a₁.unit.app (L₂.obj c)) ≫ pc.hom.app _ =
      a₁₂.unit.app c ≫ R₁₂.map (cL.hom.app c))
    (R : C) {M₂ : D} {M₁ N : E} (B₂ : L₂.obj R ⟶ M₂) (B₁ : L₁.obj M₂ ⟶ M₁) (c : M₁ ⟶ N) :
    (a₂.unit.app R ≫ R₂.map B₂) ≫ R₂.map ((a₁.unit.app M₂ ≫ R₁.map B₁) ≫ R₁.map c) ≫ pc.hom.app N =
      a₁₂.unit.app R ≫ R₁₂.map (cL.hom.app R ≫ L₁.map B₂ ≫ B₁ ≫ c) := by
  rw [R₁₂.map_comp, ← Category.assoc (a₁₂.unit.app R), ← hunit]
  have n1 := pc.hom.naturality (L₁.map B₂ ≫ B₁ ≫ c)
  have n2 := congrArg R₂.map (a₁.unit.naturality B₂)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2
  simp only [Functor.map_comp] at n2
  simp only [Category.assoc]
  rw [← n1]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% n2]

end AbsAdj

theorem toPush_eq {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    higherDirectImageToPush h q G =
      (smallEtalePullbackPushforwardAdjunction g).unit.app _ ≫
        (smallEtalePushforward g).map (higherDirectImageBaseChange h q G) := by
  refine (((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply
    (higherDirectImageToPush h q G)).symm.trans ?_
  exact Adjunction.homEquiv_unit _ _ _ _

end WeilConjectures.Etale.RScri

open WeilConjectures.Etale.RScri in
open WeilConjectures WeilConjectures.Etale in

/-- Base change maps of higher direct images compose along pasted squares -/
theorem _root_.solution {X Y X' Y' X'' Y'' : Scheme.{0}}
    {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
    {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
    (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁) (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) :
    higherDirectImageBaseChange (h₁.paste_horiz h₂) q G =
      (smallEtalePullbackComp g₁ g₂).hom.app ((higherDirectImage f q).obj G) ≫
        (smallEtalePullback g₁).map (higherDirectImageBaseChange h₂ q G) ≫
        higherDirectImageBaseChange h₁ q ((smallEtalePullback g₂').obj G) ≫
        (higherDirectImage f'' q).map ((smallEtalePullbackComp g₁' g₂').inv.app G) := by
  apply ((smallEtalePullbackPushforwardAdjunction (g₁ ≫ g₂)).homEquiv _ _).injective
  rw [higherDirectImageBaseChange, Equiv.apply_symm_apply, toPush_paste h₂ h₁ q G, Adjunction.homEquiv_unit]
  rw [toPush_eq h₂, toPush_eq h₁]
  exact adj_chain (smallEtalePullbackPushforwardAdjunction g₂) (smallEtalePullbackPushforwardAdjunction g₁)
    (smallEtalePullbackPushforwardAdjunction (g₁ ≫ g₂)) (smallEtalePullbackComp g₁ g₂)
    (smallEtalePushforwardComp g₁ g₂) (unit_pullbackComp g₁ g₂) _ _ _ _
end

end

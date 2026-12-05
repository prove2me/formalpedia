-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushExchange_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:48.337766+00:00
-- url     : https://prove2.me/submissions/dfca395e-e739-4312-8062-13bfc0255099

import Mathlib
import Definitions.hex_3d.hex_e9.Def_WeilConjectures_Etale_DerivedBaseChangeFacAppDefs
import Theorems.hex_95.hex_b7.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_hom_eq
import Theorems.hex_82.hex_03.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_eqToIso_pushforward
import Theorems.hex_3b.hex_d4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_trans

attribute [local instance] WeilConjectures.Etale.derivedBaseChangeSol_preservesInjective WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushExchange_hom_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso rightDerivedOfNatIso rightDerivedCompositionNatIso)
open WeilConjectures.Etale.DerivedPushCocycle

namespace WeilConjectures.Homological

section MateComponent

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}
  {H : D ⥤ F}
  {L₁ : C ⥤ D}
  {R₁ : D ⥤ C}
  {L₂ : E ⥤ F}
  {R₂ : F ⥤ E}

end MateComponent

section DerivedMate

variable {HY HY' HX HX' DY DY' DX DX' : Type*}
  [Category* HY]
  [Category* HY']
  [Category* HX]
  [Category* HX']
  [Category* DY]
  [Category* DY']
  [Category* DX]
  [Category* DX']
  {f : HY ⥤ HX}
  {f' : HY' ⥤ HX'}
  {gs : HX ⥤ HX'}
  {g : HX' ⥤ HX}
  {g' : HY' ⥤ HY}
  {Rf : DY ⥤ DX}
  {Rf' : DY' ⥤ DX'}
  {Lg : DX ⥤ DX'}
  {Rg : DX' ⥤ DX}
  {Rg' : DY' ⥤ DY}
  (a : gs ⊣ g)
  (A : Lg ⊣ Rg)
  (E : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg)

end DerivedMate

section EchangeDerive

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

end EchangeDerive

section Quotient

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

end Quotient

section MateQuotient

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

end MateQuotient

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

/-- The exchange of derived pushforwards through the composition isomorphisms -/
theorem _root_.solution (w : g' ≫ f = f' ≫ g) :
    (derivedPushExchange w).hom =
      (derivedPushCompositionNatIso g' f).inv ≫
        eqToHom (congrArg (fun m ↦ derivedPush m) w) ≫ (derivedPushCompositionNatIso f' g).hom := by
  have e1 : (derivedPushCompositionNatIso g' f).inv =
      (rightDerivedCompositionNatIso (smallEtalePushforward g') (smallEtalePushforward f)).inv ≫
        (rightDerivedOfNatIso (smallEtalePushforwardComp g' f)).hom := rfl
  rw [e1, derivedPushCompositionNatIso_hom_eq f' g,
    ← rightDerivedOfNatIso_eqToIso_pushforward w]
  simp only [derivedPushExchange, rightDerivedExchange, smallEtalePushforwardExchange,
    rightDerivedOfNatIso_trans, Iso.trans_hom, Iso.symm_hom, Category.assoc]

end WeilConjectures.Etale
end

end

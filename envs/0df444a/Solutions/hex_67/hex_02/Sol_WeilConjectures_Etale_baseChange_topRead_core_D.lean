-- Prove2me | solution 1 for WeilConjectures.Etale.baseChange_topRead_core_D
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:54.076026+00:00
-- url     : https://prove2.me/submissions/0c47b94a-bd04-4d15-8e00-7a35cc2dd253

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.baseChange_topRead_core_D`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)

namespace WeilConjectures.Homological

section Abstrait

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

end Abstrait

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {X P S X' P' S' : Scheme.{0}}
  {j : X ⟶ P}
  [IsOpenImmersion j]
  {p : P ⟶ S}
  {j' : X' ⟶ P'}
  [IsOpenImmersion j']
  {p' : P' ⟶ S'}
  {vP : P' ⟶ P}
  {v : S' ⟶ S}

/-- Core identity for the base change of the top reading, derived form -/
theorem _root_.solution (wP : vP ≫ p = p' ≫ v) (e : ℤ)
    {Y : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)}
    {Y' : DerivedCategory.Plus (SmallEtaleAbelianSheaf P')} {M0 M : SmallEtaleAbelianSheaf P}
    {M0' M' : SmallEtaleAbelianSheaf P'}
    (κ : Y ⟶ (DerivedCategory.Plus.singleFunctor _ e).obj M0) (c : M0 ⟶ M)
    (t : (smallEtalePullback vP).obj M0 ⟶ M0')
    (κ' : Y' ⟶ (DerivedCategory.Plus.singleFunctor _ e).obj M0') (c' : M0' ⟶ M')
    (g : (smallEtalePullback vP).obj M ⟶ M')
    (h : (pullPlus (smallEtalePullback v)).obj ((derivedPush p).obj Y) ⟶ (derivedPush p').obj Y')
    (hi : (pullPlus (smallEtalePullback v)).map ((derivedPush p).map κ) ≫
        (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ e).obj M0) ≫
        (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) e).hom.app M0 ≫
          (DerivedCategory.Plus.singleFunctor _ e).map t) = h ≫ (derivedPush p').map κ')
    (hc : (smallEtalePullback vP).map c ≫ g = t ≫ c') :
    (pullPlus (smallEtalePullback v)).map ((derivedPush p).map
        (κ ≫ (DerivedCategory.Plus.singleFunctor _ e).map c)) ≫
      (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ e).obj M) ≫
      (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) e).hom.app M ≫
        (DerivedCategory.Plus.singleFunctor _ e).map g) =
    h ≫ (derivedPush p').map (κ' ≫ (DerivedCategory.Plus.singleFunctor _ e).map c') := by
  have n1 := (derivedBaseChange wP).naturality ((DerivedCategory.Plus.singleFunctor _ e).map c)
  have n2 := (exactPlusSingleNatIso (smallEtalePullback vP) e).hom.naturality c
  simp only [Functor.comp_map] at n1 n2
  have hc' : (derivedPush p').map ((DerivedCategory.Plus.singleFunctor _ e).map
        ((smallEtalePullback vP).map c)) ≫
      (derivedPush p').map ((DerivedCategory.Plus.singleFunctor _ e).map g) =
      (derivedPush p').map ((DerivedCategory.Plus.singleFunctor _ e).map t) ≫
        (derivedPush p').map ((DerivedCategory.Plus.singleFunctor _ e).map c') := by
    simp only [← Functor.map_comp, hc]
  simp only [Functor.map_comp, Category.assoc] at hi ⊢
  erw [reassoc_of% n1, ← Functor.map_comp_assoc (derivedPush p'), n2, Functor.map_comp_assoc,
    hc', reassoc_of% hi]

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.baseChange_topRead_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:00:55.604978+00:00
-- url     : https://prove2.me/submissions/92d73890-d110-4918-91eb-f5529476edb2

import Mathlib
import Theorems.hex_78.hex_6e.Thm_WeilConjectures_Etale_derivedBaseChange_eq_exactLeftDerivedBaseChange
import Theorems.hex_af.hex_72.Thm_WeilConjectures_Homological_baseChangeHomology_topReadShiftIso

attribute [local instance] WeilConjectures.Etale.derivedBaseChangeComplex_preservesInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.baseChange_topRead_core`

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
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso)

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

/-- Core identity for the base change of the top reading -/
theorem _root_.solution (wP : vP ≫ p = p' ≫ v) (e d : ℕ)
    {Y : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)}
    {Y' : DerivedCategory.Plus (SmallEtaleAbelianSheaf P')} {M : SmallEtaleAbelianSheaf P}
    {M' : SmallEtaleAbelianSheaf P'}
    (f : Y ⟶ (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj M)
    (g : (smallEtalePullback vP).obj M ⟶ M')
    (h : (pullPlus (smallEtalePullback v)).obj ((derivedPush p).obj Y) ⟶ (derivedPush p').obj Y')
    (f' : Y' ⟶ (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj M')
    (hD : (pullPlus (smallEtalePullback v)).map ((derivedPush p).map f) ≫
        (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj M) ≫
        (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) (e : ℤ)).hom.app M ≫
          (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).map g) = h ≫ (derivedPush p').map f') :
    (smallEtalePullback v).map
        ((DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map f) ≫
          (topReadShiftIso (smallEtalePushforward p) e d).hom.app M) ≫
      (exactPlusHomologyNatIso (smallEtalePullback v) (2 * (d : ℤ))).inv.app
        ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj M)) ≫
      (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
        ((derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≫
          (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) 0).hom.app M ≫
            (DerivedCategory.Plus.singleFunctor _ 0).map g)) =
    (exactPlusHomologyNatIso (smallEtalePullback v) ((e : ℤ) + 2 * (d : ℤ))).inv.app
        ((derivedPush p).obj Y) ≫
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map h ≫
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((derivedPush p').map f') ≫
      (topReadShiftIso (smallEtalePushforward p') e d).hom.app M' := by
  have C := baseChangeHomology_topReadShiftIso (smallEtalePullbackPushforwardAdjunction vP)
    (smallEtalePullbackPushforwardAdjunction v) (smallEtalePushforwardExchange wP) e d M
  simp only [baseChangeHomology, ← derivedBaseChange_eq_exactLeftDerivedBaseChange,
    Category.assoc] at C
  have nat := (topReadShiftIso (smallEtalePushforward p') e d).hom.naturality g
  have Vn := (exactPlusHomologyNatIso (smallEtalePullback v) ((e : ℤ) + 2 * (d : ℤ))).inv.naturality
    ((derivedPush p).map f)
  simp only [Functor.comp_map] at nat Vn
  have DH := congrArg (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map hD
  simp only [Functor.map_comp, Category.assoc] at DH ⊢
  rw [reassoc_of% C]
  rw [← nat]
  rw [reassoc_of% Vn]
  rw [reassoc_of% DH]

end WeilConjectures.Etale
end

end

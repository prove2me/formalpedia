-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopReadNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:19:59.580477+00:00
-- url     : https://prove2.me/submissions/26a88ce7-11fd-494f-9af6-434436b92b8a

import Mathlib
import Theorems.hex_86.hex_c0.Thm_WeilConjectures_Etale_baseChange_topRead_core
import Theorems.hex_67.hex_02.Thm_WeilConjectures_Etale_baseChange_topRead_core_D
import Theorems.hex_5e.hex_4c.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_hom_app
import Theorems.hex_86.hex_12.Thm_WeilConjectures_Etale_shriekHomology_baseChange
import Theorems.hex_9a.hex_d1.Thm_WeilConjectures_Etale_topKappa_baseChange
import Theorems.hex_f8.hex_37.Thm_WeilConjectures_Homological_pullPlus_isLE

attribute [local instance] WeilConjectures.Etale.o3bc5e5ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopReadNatIso_baseChange`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekAb lerayShriekTopReadNatIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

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

variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

/-- The top reading commutes with base change -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    (hj : IsPullback vX j' j vP) (wP : vP ≫ p = p' ≫ v)
    [IsLocallyNoetherian S] [IsProper p] [IsLocallyNoetherian S'] [IsProper p']
    (hp : LocallyProjective K p) (hp' : LocallyProjective K p') (d ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hd' : ∀ s : S', topologicalKrullDim ↥((j' ≫ p').base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (hℓ' : IsUnit (ℓ : Γ(S', ⊤))) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℕ)
    [∀ x, (E.obj x).IsLE (e : ℤ)] [∀ x, ((E ⋙ pullPlus (smallEtalePullback vX)).obj x).IsLE (e : ℤ)]
    (hE : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (E.obj x)) = 0)
    (hE' : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj
        ((E ⋙ pullPlus (smallEtalePullback vX)).obj x)) = 0) (x : D) :
    (smallEtalePullback v).map ((lerayShriekTopReadNatIso j p hp d ℓ hd hℓ E e hE).hom.app x) ≫
        (exactPlusHomologyNatIso (smallEtalePullback v) (2 * (d : ℤ))).inv.app
          ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek j).obj
            ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (E.obj x))))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
          ((derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek j).obj
              ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (E.obj x)))) ≫
            (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) 0).hom.app
                ((shriek j).obj ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (E.obj x))) ≫
              (DerivedCategory.Plus.singleFunctor _ 0).map
                ((shriekCartesianIso j vP vX j' hj).hom.app
                    ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (E.obj x)) ≫
                  (shriek j').map ((exactPlusHomologyNatIso (smallEtalePullback vX) (e : ℤ)).inv.app
                    (E.obj x))))) =
      (exactPlusHomologyNatIso (smallEtalePullback v) ((e : ℤ) + 2 * (d : ℤ))).inv.app
          ((lerayShriekAb j p).obj (E.obj x)) ≫
        (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map
          ((lerayShriekBaseChange hj wP).app (E.obj x)) ≫
        (lerayShriekTopReadNatIso j' p' hp' d ℓ hd' hℓ'
          (E ⋙ pullPlus (smallEtalePullback vX)) e hE').hom.app x := by
  have i1 : ∀ y, ((E ⋙ pullPlus (shriek j)).obj y).IsLE (e : ℤ) :=
    fun y ↦ pullPlus_isLE (shriek j) (E.obj y) (e : ℤ)
  have i2 : ∀ y, (((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')).obj y).IsLE (e : ℤ) :=
    fun y ↦ pullPlus_isLE (shriek j') ((E ⋙ pullPlus (smallEtalePullback vX)).obj y) (e : ℤ)
  rw [lerayShriekTopReadNatIso_hom_app j p hp d ℓ hd hℓ E e hE x,
    lerayShriekTopReadNatIso_hom_app j' p' hp' d ℓ hd' hℓ' (E ⋙ pullPlus (smallEtalePullback vX)) e hE' x]
  exact baseChange_topRead_core wP e d _ _ _ _
    (baseChange_topRead_core_D wP (e : ℤ) _ _ _ _ _ _ _
      (topKappa_baseChange hj wP E (e : ℤ) x)
      ((shriekHomology_baseChange hj (e : ℤ) (E.obj x)).trans (Category.assoc _ _ _)))

end WeilConjectures.Etale
end

end

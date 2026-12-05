-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopReadNatIso_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:52.295588+00:00
-- url     : https://prove2.me/submissions/00c036b2-58e9-4d0f-9aa3-9904dde39c04

import Mathlib
import Definitions.hex_89.hex_f2.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoBaseChangeDefs
import Definitions.hex_81.hex_f0.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy

attribute [local instance] WeilConjectures.Etale.o3bc5e5ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopReadNatIso_hom_app`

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
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso topTruncationNatIso lerayShriekTopReadNatIso lerayShriekAbCornerNatIso)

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

set_option backward.isDefEq.respectTransparency.types false in
/-- Components of the top-degree edge isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℕ)
    [∀ x, (E.obj x).IsLE (e : ℤ)] [∀ x, ((E ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    (hE : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (E.obj x)) = 0) (x : D) :
    (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ E e hE).hom.app x =
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map
        (((DerivedCategory.Plus.TStructure.t.truncGEπ (e : ℤ)).app ((E ⋙ pullPlus (shriek j)).obj x) ≫
          (topTruncationNatIso (E ⋙ pullPlus (shriek j)) (e : ℤ)).hom.app x) ≫
          (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).map
            ((exactPlusHomologyNatIso (shriek j) (e : ℤ)).hom.app (E.obj x)))) ≫
        (topReadShiftIso (smallEtalePushforward p) e d).hom.app
          ((shriek j).obj ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj (E.obj x))) := by
  simp only [lerayShriekTopReadNatIso, lerayShriekAbCornerNatIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.rightUnitor_inv_app, asIso_hom, Functor.map_comp, Category.id_comp, Category.assoc]
  rfl

end WeilConjectures.Etale
end

end

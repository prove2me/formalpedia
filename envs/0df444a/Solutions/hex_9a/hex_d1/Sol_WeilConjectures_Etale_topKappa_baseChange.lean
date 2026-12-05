-- Prove2me | solution 1 for WeilConjectures.Etale.topKappa_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:45.274039+00:00
-- url     : https://prove2.me/submissions/83b984f7-0bdc-44f5-bf4d-c16de1a5e060

import Mathlib
import Definitions.hex_cc.hex_28.Def_WeilConjectures_Etale_TopKappaBaseChangeDefs
import Theorems.hex_f8.hex_37.Thm_WeilConjectures_Homological_pullPlus_isLE
import Theorems.hex_cb.hex_53.Thm_WeilConjectures_Homological_topKappa_exact
import Theorems.hex_92.hex_a0.Thm_WeilConjectures_Homological_topKappa_naturality

attribute [local instance] WeilConjectures.Etale.o3bc5iShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.topKappa_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)



namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.o3bc5gDefShriekLimits

variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in
theorem lerayShriekBaseChange_app (hj : IsPullback vX j' j vP) (wP : vP ≫ p = p' ≫ v)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (lerayShriekBaseChange hj wP).app K =
      (derivedBaseChange wP).app ((pullPlus (shriek j)).obj K) ≫
        (derivedPush p').map ((shriekBaseChangePlus hj).hom.app K) := by
  simp [lerayShriekBaseChange]
  erw [Category.comp_id]
  rfl

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso topTruncationNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

private theorem chainI {C₁ : Type*} [Category* C₁] {W Y Z U V : C₁} {f : W ⟶ Y} {ξ : Y ⟶ Z}
    {sc : Z ⟶ U} {sd : U ⟶ V} {g : W ⟶ U} {r : W ⟶ V} (h3 : f ≫ ξ ≫ sc = g) (hn : g ≫ sd = r) :
    f ≫ ξ ≫ (sc ≫ sd) = r := by
  rw [← hn, ← h3]
  simp only [Category.assoc]

private theorem chainθ {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (G : C₁ ⥤ C₂) {W₁ W₂ : C₂}
    {Y₁ Y₂ Y₃ Y₄ : C₁} (k : W₁ ⟶ W₂) (t : W₂ ⟶ G.obj Y₂) (t0 : W₁ ⟶ G.obj Y₁) (fk : Y₁ ⟶ Y₂)
    (x : Y₂ ⟶ Y₃) (σ : Y₁ ⟶ Y₄) (κ' : Y₄ ⟶ Y₃) (hθ : k ≫ t = t0 ≫ G.map fk)
    (hi : fk ≫ x = σ ≫ κ') : k ≫ t ≫ G.map x = t0 ≫ G.map σ ≫ G.map κ' := by
  rw [← Category.assoc, hθ, Category.assoc, ← G.map_comp, hi, G.map_comp]

variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

/-- The projection onto the top Leray corner commutes with base change -/
theorem _root_.solution (hj : IsPullback vX j' j vP) (wP : vP ≫ p = p' ≫ v)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℤ)
    [∀ x, ((E ⋙ pullPlus (shriek j)).obj x).IsLE e]
    [∀ x, (((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')).obj x).IsLE e] (x : D) :
    (pullPlus (smallEtalePullback v)).map ((derivedPush p).map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((E ⋙ pullPlus (shriek j)).obj x) ≫
          (topTruncationNatIso (E ⋙ pullPlus (shriek j)) e).hom.app x)) ≫
      (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ e).obj
          ((DerivedCategory.Plus.homologyFunctor _ e).obj ((E ⋙ pullPlus (shriek j)).obj x))) ≫
      (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) e).hom.app
            ((DerivedCategory.Plus.homologyFunctor _ e).obj ((E ⋙ pullPlus (shriek j)).obj x)) ≫
          (DerivedCategory.Plus.singleFunctor _ e).map
            ((exactPlusHomologyNatIso (smallEtalePullback vP) e).inv.app
                ((E ⋙ pullPlus (shriek j)).obj x) ≫
              (DerivedCategory.Plus.homologyFunctor _ e).map
                ((shriekBaseChangePlus hj).hom.app (E.obj x)))) =
    (lerayShriekBaseChange hj wP).app (E.obj x) ≫
      (derivedPush p').map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app
            (((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')).obj x) ≫
          (topTruncationNatIso ((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')) e).hom.app
            x) := by
  have : ∀ y, (((E ⋙ pullPlus (shriek j)) ⋙ pullPlus (smallEtalePullback vP)).obj y).IsLE e :=
    fun y ↦ pullPlus_isLE (smallEtalePullback vP) ((E ⋙ pullPlus (shriek j)).obj y) e
  have h3 := topKappa_exact (smallEtalePullback vP) (E ⋙ pullPlus (shriek j)) e x
  have hn := topKappa_naturality ((E ⋙ pullPlus (shriek j)) ⋙ pullPlus (smallEtalePullback vP))
    ((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')) e x x
    ((shriekBaseChangePlus hj).hom.app (E.obj x))
  have hθ := (derivedBaseChange wP).naturality
    ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((E ⋙ pullPlus (shriek j)).obj x) ≫
      (topTruncationNatIso (E ⋙ pullPlus (shriek j)) e).hom.app x)
  have inner :
      (pullPlus (smallEtalePullback vP)).map
          ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((E ⋙ pullPlus (shriek j)).obj x) ≫
            (topTruncationNatIso (E ⋙ pullPlus (shriek j)) e).hom.app x) ≫
        (exactPlusSingleNatIso (smallEtalePullback vP) e).hom.app
            ((DerivedCategory.Plus.homologyFunctor _ e).obj ((E ⋙ pullPlus (shriek j)).obj x)) ≫
          (DerivedCategory.Plus.singleFunctor _ e).map
            ((exactPlusHomologyNatIso (smallEtalePullback vP) e).inv.app
                ((E ⋙ pullPlus (shriek j)).obj x) ≫
              (DerivedCategory.Plus.homologyFunctor _ e).map
                ((shriekBaseChangePlus hj).hom.app (E.obj x))) =
        (shriekBaseChangePlus hj).hom.app (E.obj x) ≫
          (DerivedCategory.Plus.TStructure.t.truncGEπ e).app
              (((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')).obj x) ≫
            (topTruncationNatIso ((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')) e).hom.app
              x := by
    rw [(DerivedCategory.Plus.singleFunctor _ e).map_comp]
    exact chainI h3 hn
  rw [lerayShriekBaseChange_app, Category.assoc]
  exact chainθ (derivedPush p') _ _ _ _ _ _ _ hθ inner
end Etale
end WeilConjectures
end

end

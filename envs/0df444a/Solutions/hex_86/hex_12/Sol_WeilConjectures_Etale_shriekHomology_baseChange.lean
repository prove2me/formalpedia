-- Prove2me | solution 1 for WeilConjectures.Etale.shriekHomology_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:36.276895+00:00
-- url     : https://prove2.me/submissions/5ff1d165-035f-4504-ad89-0df8314b1e47

import Mathlib
import Definitions.hex_89.hex_f2.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoBaseChangeDefs
import Theorems.hex_2b.hex_30.Thm_WeilConjectures_Homological_plusSquareIso_homology

attribute [local instance] WeilConjectures.Etale.o3bc5e5ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekHomology_baseChange`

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
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso)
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

variable {X P S X' P' S' : Scheme.{0}}
  {j : X ⟶ P}
  [IsOpenImmersion j]
  {j' : X' ⟶ P'}
  [IsOpenImmersion j']
  {vX : X' ⟶ X}
  {vP : P' ⟶ P}

/-- $H^ej_!\cong j_!H^e$ commutes with base change -/
theorem _root_.solution (hj : IsPullback vX j' j vP) (e : ℤ)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (smallEtalePullback vP).map ((exactPlusHomologyNatIso (shriek j) e).hom.app K) ≫
        (shriekCartesianIso j vP vX j' hj).hom.app ((DerivedCategory.Plus.homologyFunctor _ e).obj K) ≫
        (shriek j').map ((exactPlusHomologyNatIso (smallEtalePullback vX) e).inv.app K) =
      ((exactPlusHomologyNatIso (smallEtalePullback vP) e).inv.app ((pullPlus (shriek j)).obj K) ≫
        (DerivedCategory.Plus.homologyFunctor _ e).map ((shriekBaseChangePlus hj).hom.app K)) ≫
        (exactPlusHomologyNatIso (shriek j') e).hom.app ((pullPlus (smallEtalePullback vX)).obj K) := by
  have h2 := plusSquareIso_homology (shriekCartesianIso j vP vX j' hj).symm e K
  have hσ : (shriekBaseChangePlus hj).hom =
      (plusSquareIso (shriekCartesianIso j vP vX j' hj).symm).inv := rfl
  rw [hσ, ← cancel_epi ((DerivedCategory.Plus.homologyFunctor _ e).map
      ((plusSquareIso (shriekCartesianIso j vP vX j' hj).symm).hom.app K) ≫
    (exactPlusHomologyNatIso (smallEtalePullback vP) e).hom.app ((pullPlus (shriek j)).obj K))]
  simp only [Category.assoc]
  erw [reassoc_of% h2]
  rw [Iso.symm_hom, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

end WeilConjectures.Etale
end

end

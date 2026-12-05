-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactSingle_resolution_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:46.311565+00:00
-- url     : https://prove2.me/submissions/0c2690b6-587b-467e-8064-33a2453a3cfa

import Mathlib
import Definitions.hex_e6.hex_50.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat
import Theorems.hex_e8.hex_e1.Thm_WeilConjectures_TraceFormula_Additivity_pullQIso_eq_mapPlusQIso
import Theorems.hex_fa.hex_9a.Thm_WeilConjectures_PoincareDuality_TraceFK_exactPlusResolution_augmentation_square
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactSingle_resolution_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Glue (isIso_rightDerivedFunctorPlusUnit_of_exact)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.CurveTrace.DerivedResolution (acyclicComplexIso)
namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem rightDerivedExactNatIso_complex_fac [EnoughInjectives A]
    (L : CochainComplex.Plus A) :
    letI : IsIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient A).obj L)) :=
        isIso_rightDerivedFunctorPlusUnit_of_exact F _
    (rightDerivedExactNatIso F).hom.app (DerivedCategory.Plus.Q.obj L) ≫
        (mapPlusQIso F L).hom = (acyclicComplexIso F L).hom := by
  let J := (HomotopyCategory.Plus.quotient A).obj L
  let u := F.rightDerivedFunctorPlusUnit.app J
  letI : IsIso u := isIso_rightDerivedFunctorPlusUnit_of_exact F J
  apply (cancel_epi u).mp
  change u ≫ ((rightDerivedExactNatIso F).hom.app (DerivedCategory.Plus.Qh.obj J) ≫
      (mapPlusQIso F L).hom) =
    u ≫ (inv u ≫ DerivedCategory.Plus.Qh.map
      (WeilConjectures.CurveTrace.functorHomotopyPlusIso F L).hom)
  rw [← Category.assoc, rightDerivedExactNatIso_unit F J]
  rw [← pullQIso_eq_mapPlusQIso F L]
  change (pullFactors F).inv.app J ≫ (pullFactors F).hom.app J = _
  rw [Iso.inv_hom_id_app]
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
    WeilConjectures.CurveTrace.functorHomotopyPlusIso_hom, CategoryTheory.Functor.map_id]
  rfl

variable [F.PreservesInjectiveObjects]

/-- The derived functor of an exact functor on a resolution -/
theorem _root_.solution [EnoughInjectives A]
    {X : A} (R : InjectiveResolution X) :
    let J := exactMappedInjectiveResolution F R
    let d : resolutionPlus J ≅ F.mapCochainComplexPlus.obj (resolutionPlus R) :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso F R)
    (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
      (exactPlusSingleNatIso F 0).hom.app X ≫ toResolutionPlus J ≫
        DerivedCategory.Plus.Q.map d.hom = (derivedPushResolutionIso F R).hom := by
  intro J d
  have ha := exactPlusResolution_augmentation_square F R
  have hn := (rightDerivedExactNatIso F).hom.naturality (toResolutionPlus R)
  have hu := rightDerivedExactNatIso_complex_fac F (resolutionPlus R)
  calc
    _ = (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
        (pullPlus F).map (toResolutionPlus R) ≫ (mapPlusQIso F (resolutionPlus R)).hom := by
      rw [ha]
    _ = F.rightDerivedFunctorPlus.map (toResolutionPlus R) ≫
        (rightDerivedExactNatIso F).hom.app (DerivedCategory.Plus.Q.obj (resolutionPlus R)) ≫
        (mapPlusQIso F (resolutionPlus R)).hom := by rw [← reassoc_of% hn]
    _ = F.rightDerivedFunctorPlus.map (toResolutionPlus R) ≫
        (acyclicComplexIso F (resolutionPlus R)).hom := by rw [hu]
    _ = _ := rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end

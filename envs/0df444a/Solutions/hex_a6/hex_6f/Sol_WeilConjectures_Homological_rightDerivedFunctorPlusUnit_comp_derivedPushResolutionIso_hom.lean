-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:52.51612+00:00
-- url     : https://prove2.me/submissions/7f33ba49-9076-4f3f-b422-d4a8b578382f

import Mathlib
import Definitions.hex_e6.hex_50.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus derivedPushResolutionIso)
open WeilConjectures.CurveTrace (functorHomotopyPlusIso_hom)
open WeilConjectures.CurveTrace.DerivedResolution (acyclicComplexIso)

namespace WeilConjectures.Homological

section Homologie

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Homologie

section Resolution

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {P : A ⥤ C}
  {P' : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [P.Additive]
  [P'.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects]
  [P'.PreservesInjectiveObjects]
  {X : A}
  (R : InjectiveResolution X)

omit [HasDerivedCategory C] in

/-- The derived unit followed by the resolution isomorphism is the identity -/
theorem _root_.solution {E : Type*} [Category* E]
    [Abelian E] [HasDerivedCategory E] (F : A ⥤ E) [F.Additive] {Y : A}
    (S : InjectiveResolution Y) :
    F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus S)) ≫
        F.rightDerivedFunctorPlus.map (inv (toResolutionPlus S)) ≫
          (derivedPushResolutionIso F S).hom = 𝟙 _ := by
  simp only [derivedPushResolutionIso, acyclicComplexIso, Iso.trans_hom, Functor.mapIso_hom,
    asIso_hom, Iso.symm_hom, asIso_inv, functorHomotopyPlusIso_hom]
  rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    IsIso.hom_inv_id_assoc]
  exact DerivedCategory.Plus.Qh.map_id _

end Resolution

end WeilConjectures.Homological
end

end

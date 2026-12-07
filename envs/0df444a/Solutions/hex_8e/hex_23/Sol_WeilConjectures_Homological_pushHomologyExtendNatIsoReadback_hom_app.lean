-- Prove2me | solution 1 for WeilConjectures.Homological.pushHomologyExtendNatIsoReadback_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:12.411149+00:00
-- url     : https://prove2.me/submissions/d12b8a8d-ca9a-4c8a-9db7-8a89fa5a3cc8

import Mathlib
import Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat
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
# Solution of `WeilConjectures.Homological.pushHomologyExtendNatIsoReadback_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (extendMapG)
open WeilConjectures.PoincareDuality.TraceFK (pushHomologyExtendNatIsoReadback extendPushNatIso)

namespace WeilConjectures.Homological

section Complexes

open private WeilConjectures.PoincareDuality.TraceFK.pushHomologyExtendNatIso WeilConjectures.PoincareDuality.TraceFK.extendReadNatIso from Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Components of the cohomology of an extended pushed complex -/
theorem _root_.solution (F : C ⥤ D) [F.Additive] (n : ℕ)
    (M : CochainComplex C ℕ) :
    (pushHomologyExtendNatIsoReadback F n).hom.app M =
      HomologicalComplex.homologyMap
          (extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex _).obj M)))
          (n : ℤ) ≫
        (((F.mapHomologicalComplex _).obj M).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).hom := by
  simp only [pushHomologyExtendNatIsoReadback,
    WeilConjectures.PoincareDuality.TraceFK.pushHomologyExtendNatIso,
    WeilConjectures.PoincareDuality.TraceFK.extendReadNatIso, extendPushNatIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, NatIso.ofComponents_hom_app, asIso_hom,
    HomologicalComplex.homologyFunctor_map, Category.id_comp]
  repeat erw [Category.id_comp]

end Complexes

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

end Resolution

end WeilConjectures.Homological
end

end

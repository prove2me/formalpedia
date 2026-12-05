-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.derivedCompIso_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:06.892046+00:00
-- url     : https://prove2.me/submissions/346569d9-da98-485a-80d7-5e585e8e8ee8

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.derivedCompIso_Q`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section DerivedQ

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The composition isomorphism of derived functors on a complex -/
theorem _root_.solution (P : CochainComplex C ℤ) :
    (derivedCompIso F H).hom.app (DerivedCategory.Q.obj P) =
      H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        H.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).hom.app P) ≫
        (F ⋙ H).mapDerivedCategoryFactors.inv.app P := by
  have := congrArg (fun t => NatTrans.app t P)
    ((Localization.fullyFaithfulWhiskeringLeft
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
      (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory E)).map_preimage
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight F.mapDerivedCategoryFactors H.mapDerivedCategory ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) H.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)) DerivedCategory.Q ≪≫
        (F ⋙ H).mapDerivedCategoryFactors.symm).hom)
  simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Category.id_comp] at this
  exact this.trans (Category.id_comp _)

end DerivedQ

end WeilConjectures.CurveTrace.Trace
end

end

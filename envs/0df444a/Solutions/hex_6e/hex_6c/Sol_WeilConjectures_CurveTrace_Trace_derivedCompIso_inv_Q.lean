-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.derivedCompIso_inv_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:29:51.651901+00:00
-- url     : https://prove2.me/submissions/d42ed474-90e4-4bfb-a21c-868a5a2da12b

import Mathlib
import Theorems.hex_b0.hex_46.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_Q

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.derivedCompIso_inv_Q`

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

/-- The inverse composition isomorphism of derived functors on a complex -/
theorem _root_.solution (P : CochainComplex C ℤ) :
    (derivedCompIso F H).inv.app (DerivedCategory.Q.obj P) =
      (F ⋙ H).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).inv.app P) ≫
        H.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app P) := by
  have he : (derivedCompIso F H).app (DerivedCategory.Q.obj P) =
      H.mapDerivedCategory.mapIso (F.mapDerivedCategoryFactors.app P) ≪≫
        H.mapDerivedCategoryFactors.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≪≫
        DerivedCategory.Q.mapIso
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).app P) ≪≫
        ((F ⋙ H).mapDerivedCategoryFactors.app P).symm :=
    Iso.ext (by rw [Iso.app_hom, derivedCompIso_Q]; rfl)
  have hi := congrArg Iso.inv he
  rw [Iso.app_inv] at hi
  rw [hi]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, Iso.app_hom,
    Category.assoc]

end DerivedQ

end WeilConjectures.CurveTrace.Trace
end

end

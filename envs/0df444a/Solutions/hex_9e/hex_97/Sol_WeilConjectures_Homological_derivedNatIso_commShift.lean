-- Prove2me | solution 1 for WeilConjectures.Homological.derivedNatIso_commShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:10.583188+00:00
-- url     : https://prove2.me/submissions/401fc423-2ef5-402c-b53a-449206a85028

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Theorems.hex_56.hex_60.Thm_WeilConjectures_Homological_natTransCommShift_of_whiskerLeft_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedNatIso_commShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso)

namespace WeilConjectures.Homological

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

private instance shp5_mapHC {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) ℤ := ⟨fun a ↦ by
  ext K i
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, NatTrans.mapHomologicalComplex_app_f,
    CochainComplex.shiftFunctor_map_f']
  erw [Category.id_comp, Category.comp_id]
  rfl⟩

/-- The derived isomorphism induced by an isomorphism of exact functors commutes with shifts -/
theorem _root_.solution {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) : NatTrans.CommShift (derivedNatIso e).hom ℤ := by
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  have hw : Functor.whiskerLeft Q (derivedNatIso e).hom =
      (F.mapDerivedCategoryFactors ≪≫
        Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
          G.mapDerivedCategoryFactors.symm).hom :=
    (Localization.fullyFaithfulWhiskeringLeft Q (HomologicalComplex.quasiIso C (.up ℤ))
      (DerivedCategory D)).map_preimage _
  have : NatTrans.CommShift (Functor.whiskerLeft Q (derivedNatIso e).hom) ℤ := by
    rw [hw]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, NatIso.mapHomologicalComplex]
    infer_instance
  exact natTransCommShift_of_whiskerLeft_localization Q (HomologicalComplex.quasiIso C (.up ℤ)) _

end WeilConjectures.Homological
end

end

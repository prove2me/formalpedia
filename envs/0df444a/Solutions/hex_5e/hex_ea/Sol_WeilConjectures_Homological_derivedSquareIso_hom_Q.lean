-- Prove2me | solution 1 for WeilConjectures.Homological.derivedSquareIso_hom_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:33:28.853422+00:00
-- url     : https://prove2.me/submissions/a319dfcc-d454-4b56-a857-3ccd975c873c

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso
import Theorems.hex_b0.hex_46.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_Q
import Theorems.hex_6e.hex_6c.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_inv_Q
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedSquareIso_hom_Q`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal
end

end

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedNatIso_Q)
open WeilConjectures.CurveTrace.Trace (derivedCompIso_Q derivedCompIso_inv_Q)

namespace WeilConjectures.Homological

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

end

section

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

/-- The derived square isomorphism on the image of a complex -/
theorem _root_.solution (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (K : CochainComplex A ℤ) :
    (derivedSquareIso α).hom.app (DerivedCategory.Q.obj K) =
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app K) ≫
        F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (ComplexShape.up ℤ)).hom.app K ≫
            (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app K ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (F₃ ⋙ F₄)) (ComplexShape.up ℤ)).inv.app K) ≫
        F₄.mapDerivedCategoryFactors.inv.app ((F₃.mapHomologicalComplex _).obj K) ≫
        F₄.mapDerivedCategory.map (F₃.mapDerivedCategoryFactors.inv.app K) := by
  simp only [derivedSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, derivedCompIso_Q,
    derivedNatIso_Q, derivedCompIso_inv_Q, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp]
  simp only [Category.assoc]

end

section Mate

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
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {G : A ⥤ C}
  {H : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [G.Additive]
  [H.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁]
  [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂]
  [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [PreservesFiniteLimits H]
  [PreservesFiniteColimits H]

end Mate

end WeilConjectures.Homological
end

end

-- Prove2me | solution 1 for WeilConjectures.Homological.derivedHomology_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:33:26.500563+00:00
-- url     : https://prove2.me/submissions/ed8f3d3c-a54e-4f63-a63a-14031a51b9f9

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso
import Theorems.hex_96.hex_f7.Thm_WeilConjectures_Homological_derivedHomology_compIso
import Theorems.hex_18.hex_8e.Thm_WeilConjectures_Homological_derivedHomology_natIso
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
# Solution of `WeilConjectures.Homological.derivedHomology_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)


namespace WeilConjectures.Homological

section ShortComplexComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end ShortComplexComp

section Cochain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]


end Cochain

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

end Derived

section DerivedFun

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

end DerivedFun

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

/-- Cohomology of a square of derived exact functors -/
theorem _root_.solution (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (i : ℤ) (M : DerivedCategory A) :
    (DerivedCategory.homologyFunctor D i).map ((derivedSquareIso α).hom.app M) ≫
        (dHN F₄ i).hom.app (F₃.mapDerivedCategory.obj M) ≫ F₄.map ((dHN F₃ i).hom.app M) =
      (dHN F₂ i).hom.app (F₁.mapDerivedCategory.obj M) ≫ F₂.map ((dHN F₁ i).hom.app M) ≫
        α.hom.app ((DerivedCategory.homologyFunctor A i).obj M) := by
  rw [← derivedHomology_compIso F₃ F₄ i M]
  simp only [derivedSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  rw [← Functor.map_comp_assoc (DerivedCategory.homologyFunctor D i)
    ((derivedCompIso F₃ F₄).inv.app M), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, derivedHomology_natIso α i M, reassoc_of% (derivedHomology_compIso F₁ F₂ i M)]

end Carre

section CarreSingle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end CarreSingle

end WeilConjectures.Homological
end

end

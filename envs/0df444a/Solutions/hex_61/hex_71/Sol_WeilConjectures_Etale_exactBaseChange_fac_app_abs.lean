-- Prove2me | solution 1 for WeilConjectures.Etale.exactBaseChange_fac_app_abs
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:50.860664+00:00
-- url     : https://prove2.me/submissions/c46881ab-0b7c-4035-942e-d5cbfd0c9233

import Mathlib
import Theorems.hex_47.hex_f8.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_counit_fac
import Theorems.hex_96.hex_ab.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_unit_fac
import Theorems.hex_b2.hex_83.Thm_WeilConjectures_Homological_mateEquiv_symm_derived_fac
import Theorems.hex_2c.hex_51.Thm_WeilConjectures_Homological_rightDerivedExchange_fac_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exactBaseChange_fac_app_abs`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)


namespace WeilConjectures.Homological

section MateUnit

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}

end MateUnit

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

section Aux

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]

variable [EnoughInjectives B]

end Aux

section Faisceaux

variable {P X V Y : Scheme.{0}}
  (jP : P ⟶ X)
  [IsOpenImmersion jP]
  (jV : V ⟶ Y)
  [IsOpenImmersion jV]

end Faisceaux

section Abstrait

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
  [EnoughInjectives C]
  [EnoughInjectives D]
  {F : A ⥤ B}
  {J : B ⥤ D}
  {I : A ⥤ C}
  {G : C ⥤ D}
  {RI : C ⥤ A}
  {RJ : D ⥤ B}
  [F.Additive]
  [J.Additive]
  [I.Additive]
  [G.Additive]
  [RI.Additive]
  [RJ.Additive]
  [PreservesFiniteLimits J]
  [PreservesFiniteColimits J]
  [PreservesFiniteLimits I]
  [PreservesFiniteColimits I]
  [I.PreservesInjectiveObjects]
  [RI.PreservesInjectiveObjects]
  [G.PreservesInjectiveObjects]
  [F.PreservesInjectiveObjects]
  (adjI : I ⊣ RI)
  (adjJ : J ⊣ RJ)
  (ε : RI ⋙ F ≅ G ⋙ RJ)

omit [EnoughInjectives B] [I.PreservesInjectiveObjects] [F.PreservesInjectiveObjects] in

/-- Abstract derived base change map for exact left adjoints, read through the units -/
theorem _root_.solution (K : HomotopyCategory.Plus A) :
    (pullPlus J).map (F.rightDerivedFunctorPlusUnit.app K) ≫
        ((mateEquiv (exactLeftDerivedRightAdjunction adjI)
          (exactLeftDerivedRightAdjunction adjJ)).symm (rightDerivedExchange ε).hom).app
          (DerivedCategory.Plus.Qh.obj K) =
      (pullFactors J).hom.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map
          (((mateEquiv (mapHomotopyCategoryPlusAdjunction adjI)
              (mapHomotopyCategoryPlusAdjunction adjJ)).symm
            (mapHomotopyCategoryPlusExchange ε)).app K) ≫
          G.rightDerivedFunctorPlusUnit.app (I.mapHomotopyCategoryPlus.obj K) ≫
            G.rightDerivedFunctorPlus.map ((pullFactors I).inv.app K) :=
  mateEquiv_symm_derived_fac (mapHomotopyCategoryPlusAdjunction adjI)
    (mapHomotopyCategoryPlusAdjunction adjJ) (exactLeftDerivedRightAdjunction adjI)
    (exactLeftDerivedRightAdjunction adjJ) (mapHomotopyCategoryPlusExchange ε)
    (rightDerivedExchange ε).hom F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    RJ.rightDerivedFunctorPlusUnit RI.rightDerivedFunctorPlusUnit (pullFactors J) (pullFactors I)
    (fun K ↦ exactLeftDerivedRightAdjunction_unit_fac adjI K)
    (fun M ↦ exactLeftDerivedRightAdjunction_counit_fac adjJ M)
    (fun N ↦ rightDerivedExchange_fac_app ε N) K

end Abstrait

variable {P X V Y : Scheme.{0}}
  (jP : P ⟶ X)
  [IsOpenImmersion jP]
  (jV : V ⟶ Y)
  [IsOpenImmersion jV]

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.Homological.cochainHomologyNatIso_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:19.714968+00:00
-- url     : https://prove2.me/submissions/b8b2a0fa-6b3c-4367-a63d-c7d2f618931c

import Mathlib
import Theorems.hex_94.hex_be.Thm_WeilConjectures_Homological_cochainHomologyNatIso_hom_app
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
# Solution of `WeilConjectures.Homological.cochainHomologyNatIso_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits



open private WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

namespace WeilConjectures.Homological

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

/-- $H^aF\cong FH^a$ on complexes commutes with shifts -/
theorem _root_.solution (n a a' : ℤ) (h : n + a = a') (K : CochainComplex A ℤ) :
    (cHN F a).hom.app (K⟦n⟧) ≫
        F.map (((HomologicalComplex.homologyFunctor A (.up ℤ) 0).shiftIso n a a' h).hom.app K) =
      (HomologicalComplex.homologyFunctor B (.up ℤ) a).map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K) ≫
        ((HomologicalComplex.homologyFunctor B (.up ℤ) 0).shiftIso n a a' h).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (cHN F a').hom.app K := by
  rw [cochainHomologyNatIso_hom_app, cochainHomologyNatIso_hom_app]
  change _ ≫ F.map ((CochainComplex.ShiftSequence.shiftIso A n a a' h).hom.app K) =
    _ ≫ (CochainComplex.ShiftSequence.shiftIso B n a a' h).hom.app _ ≫ _
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app, CochainComplex.ShiftSequence.shiftIso_hom_app]
  have nat := ShortComplex.mapHomologyIso_hom_naturality
    ((CochainComplex.shiftShortComplexFunctorIso A n a a' h).hom.app K) F
  erw [← nat]
  rw [← Category.assoc]
  congr 1
  change _ = ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor B (.up ℤ) a).map
    (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K)) ≫ _
  rw [← ShortComplex.homologyMap_comp]
  congr 1
  ext <;> (simp [HomologicalComplex.XIsoOfEq, eqToHom_map]; erw [Category.id_comp])

end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Plus

end WeilConjectures.Homological
end

end

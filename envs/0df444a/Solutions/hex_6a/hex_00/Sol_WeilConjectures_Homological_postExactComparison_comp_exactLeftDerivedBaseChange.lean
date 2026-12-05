-- Prove2me | solution 1 for WeilConjectures.Homological.postExactComparison_comp_exactLeftDerivedBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:43.590061+00:00
-- url     : https://prove2.me/submissions/d220a744-a26c-4d84-b2fd-688b6184b352

import Mathlib
import Theorems.hex_39.hex_c0.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app
import Theorems.hex_2d.hex_89.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlus_mate_eq_gammaP
import Theorems.hex_d5.hex_8a.Thm_WeilConjectures_Homological_postExactComparison_fac

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.postExactComparison_comp_exactLeftDerivedBaseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (rho rho_fac rhoUnit_app)

namespace WeilConjectures.Homological

section Comparison

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

end Comparison

section BaseChange

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

/-- The derived base change map through the post-exact comparison -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) :
    postExactComparison P L₂ ≫ exactLeftDerivedBaseChange adj₁ adj₂ ε =
      rho L₁ ((mateEquiv adj₁ adj₂).symm ε.hom) := by
  refine (P ⋙ L₂).rightDerivedFunctorPlus.hom_ext_of_isLeftKanExtension
    (P ⋙ L₂).rightDerivedFunctorPlusUnit _ _ (NatTrans.ext (funext fun K ↦ ?_))
  change (P ⋙ L₂).rightDerivedFunctorPlusUnit.app K ≫
      ((postExactComparison P L₂).app (DerivedCategory.Plus.Qh.obj K) ≫
        (exactLeftDerivedBaseChange adj₁ adj₂ ε).app (DerivedCategory.Plus.Qh.obj K)) =
    (P ⋙ L₂).rightDerivedFunctorPlusUnit.app K ≫
      (rho L₁ ((mateEquiv adj₁ adj₂).symm ε.hom)).app (DerivedCategory.Plus.Qh.obj K)
  rw [rho_fac, rhoUnit_app, reassoc_of% (postExactComparison_fac P L₂ K)]
  erw [exactLeftDerivedBaseChange_fac_app, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    mapHomotopyCategoryPlus_mate_eq_gammaP]

end BaseChange

end WeilConjectures.Homological
end

end

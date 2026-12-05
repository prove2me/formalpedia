-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.PhiGood_single_of_res
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:54.060883+00:00
-- url     : https://prove2.me/submissions/6745f477-ffbe-4d1f-a548-e43cc7ad5e11

import Mathlib
import Definitions.hex_5a.hex_ac.Def_WeilConjectures_TraceFormula_ProjResGlue
import Theorems.hex_d0.hex_c7.Thm_WeilConjectures_TraceFormula_Proj_bijective_mapHom_of_isLE_isGE
import Theorems.hex_c7.hex_68.Thm_WeilConjectures_TraceFormula_Proj_bijective_of_iso_source

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.PhiGood_single_of_res`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Shift

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

variable {Φ}

end Shift

section Gabber

open Abelian DerivedCategory

universe w w' t t' u u' v v'

variable {𝒜 : Type u}
  [Category.{v} 𝒜]
  [Abelian 𝒜]
  [HasExt.{w} 𝒜]
  [HasDerivedCategory.{t} 𝒜]
  {ℬ : Type u'}
  [Category.{v'} ℬ]
  [Abelian ℬ]
  [HasExt.{w'} ℬ]
  [HasDerivedCategory.{t'} ℬ]
  (R : 𝒜 ⥤ ℬ)
  [R.Additive]
  [PreservesFiniteLimits R]
  [PreservesFiniteColimits R]

end Gabber

section TExact

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

end TExact

section Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {Z Z' : Scheme.{0}} (i : Z' ⟶ Z)

/-- A sheaf with bijective restriction maps is good -/
theorem _root_.solution {A : SmallEtaleAbelianSheaf Z}
    (hA : ∀ q, Function.Bijective (GabberAffine.res i A q)) (n : ℤ) :
    ΦGood (res i) (VT (topEtale Z)) ((singleFunctor _ n).obj A) := by
  refine ΦGood.of_forall fun q ↦ ?_
  let e : ((singleFunctor _ n).obj A)⟦q⟧ ≅ ((singleFunctor _ 0).obj A)⟦q - n⟧ :=
    (shiftFunctor _ q).mapIso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app A).symm ≪≫
      ((shiftFunctorAdd' _ (-n) q (q - n) (by omega)).app _).symm
  refine bijective_of_iso e.symm ?_
  rcases lt_or_ge (q - n) 0 with h | h
  · refine bijective_of_iso_source _ ((shiftFunctorZero _ ℤ).app (VT (topEtale Z))) ?_
    exact bijective_mapHom_of_isLE_isGE (res i) (VT (topEtale Z)) (isGE_res_obj i)
      (isLE_res_VT i _) 0 (q - n) 0 ((singleFunctor _ 0).obj A) (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = q - n := ⟨(q - n).toNat, by omega⟩
    rw [← hm]
    exact (bijective_resGabberAffine_iff i A m).1 (hA m)

section BC

variable {X Y X' Y' : Scheme.{0}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
  {F : SmallEtaleAbelianSheaf Y}
  (R : InjectiveResolution F)

end BC

end Etale

end WeilConjectures.TraceFormula.Proj
end

end

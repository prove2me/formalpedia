-- Prove2me | solution 1 for WeilConjectures.Etale.spec_sections_restrict_bijective_of_codimTwo
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:20.59478+00:00
-- url     : https://prove2.me/submissions/3040f705-3447-45c5-a3aa-f01055711a0f

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Theorems.hex_68.hex_8f.Thm_AlgebraicGeometry_Scheme_Modules_structureSheaf_isInvertible
import Theorems.hex_98.hex_60.Thm_AlgebraicGeometry_spec_stalk_normal_domain
import Theorems.hex_8e.hex_d2.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.spec_sections_restrict_bijective_of_codimTwo`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

/-- Hartogs for a noetherian normal domain -/
theorem _root_.solution
    (A : Type u) [ringA : CommRing A] [noetherianA : IsNoetherianRing A]
    [domainA : IsDomain A] [normalA : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    Function.Bijective ((Spec (.of A)).presheaf.map
        (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) ∧
      Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (.of A)).presheaf.map
          (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) := by
  have hstalk : ∀ x : Spec (.of A), x ∈ (⊤ : (Spec (.of A)).Opens) →
      IsDomain ((Spec (.of A)).presheaf.stalk x) ∧
        IsIntegrallyClosed ((Spec (.of A)).presheaf.stalk x) :=
    fun x _ => AlgebraicGeometry.spec_stalk_normal_domain A x
  have hlow : ∀ x : Spec (.of A), x ∈ (⊤ : (Spec (.of A)).Opens) →
      ringKrullDim ((Spec (.of A)).presheaf.stalk x) ≤ 1 →
        x ∈ (V : (Spec (.of A)).Opens) := by
    intro x _ hx
    by_contra hout
    have hheight : 2 ≤ x.asIdeal.height := hV x hout
    have _ : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
    let R : CommRingCat := CommRingCat.of A
    let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal
      ((Spec R).presheaf.stalk x)] at hx
    have hheightLe : x.asIdeal.height ≤ 1 := by exact_mod_cast hx
    have himpossible : (2 : ℕ∞) ≤ 1 := hheight.trans hheightLe
    norm_num at himpossible
  have hartogs :=
    Scheme.Modules.IsInvertible.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
      (X := Spec (.of A)) ⊤ (V : (Spec (.of A)).Opens) hstalk hlow
      (Scheme.Modules.structureSheaf_isInvertible (Spec (.of A)))

  have key : ∀ (W : (Spec (.of A)).Opens) (_ : W = (V : (Spec (.of A)).Opens)) (h : W ≤ ⊤),
      Function.Bijective ((Spec (.of A)).presheaf.map (homOfLE h).op) →
        Function.Bijective ((Spec (.of A)).presheaf.map
          (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) := by
    rintro W rfl h hb
    exact hb
  have hres := key (⊤ ⊓ (V : (Spec (.of A)).Opens)) (top_inf_eq _) inf_le_left hartogs
  refine ⟨hres, ?_⟩
  exact hres.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv)
end

end

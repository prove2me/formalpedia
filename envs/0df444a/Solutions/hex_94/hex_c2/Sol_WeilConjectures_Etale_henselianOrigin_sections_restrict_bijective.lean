-- Prove2me | solution 1 for WeilConjectures.Etale.henselianOrigin_sections_restrict_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:33:51.748354+00:00
-- url     : https://prove2.me/submissions/ca1a8c8b-4425-401e-8741-d0e21c9554f1

import Mathlib
import Theorems.hex_3c.hex_7b.Thm_WeilConjectures_Etale_bijective_restrict_preimage_of_isIso
import Theorems.hex_7a.hex_f5.Thm_WeilConjectures_Etale_bijective_specRestrict_congr
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_db.hex_c9.Thm_WeilConjectures_Etale_tHenselization_sections_restrict_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.henselianOrigin_sections_restrict_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Hartogs on $V'$: $\Gamma(\operatorname{Spec}A\langle t\rangle)\to\Gamma(V')$ is bijective -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let R := Polynomial.henselianOrigin A
    let q : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A R))
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (show q ⁻¹ᵁ V ≤ ⊤ from le_top)).op) := by
  intro R q
  obtain ⟨c⟩ := exists_pairHenselization_origin_algEquiv A
  have h28 := (tHenselization_sections_restrict_bijective A V hV).1
  let T := THens A (maximalIdeal A)
  let qT : Spec (.of T) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (tBase A (maximalIdeal A)))
  let φ : Spec (.of R) ⟶ Spec (.of T) := Spec.map (c.toRingEquiv.toCommRingCatIso.hom)
  have hc : CommRingCat.ofHom (tBase A (maximalIdeal A)) ≫ c.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap A R) := by
    ext a
    exact c.commutes (Polynomial.C a)
  have hq : q = φ ≫ qT := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, hc]
  have hO : q ⁻¹ᵁ (V : (Spec (.of A)).Opens) = φ ⁻¹ᵁ (qT ⁻¹ᵁ (V : (Spec (.of A)).Opens)) := by
    rw [hq]; rfl
  exact bijective_specRestrict_congr hO (bijective_restrict_preimage_of_isIso φ _ h28)

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_milnor_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:45.372546+00:00
-- url     : https://prove2.me/submissions/178fe894-4793-4d02-a638-14ff04e8c685

import Mathlib
import Theorems.hex_39.hex_24.Thm_WeilConjectures_PoincareDuality_AcycLocal_baseA_piA1_eq
import Theorems.hex_68.hex_30.Thm_WeilConjectures_PoincareDuality_AcycLocal_exists_originData
import Theorems.hex_25.hex_c0.Thm_WeilConjectures_PoincareDuality_AcycLocal_milnor_isPushout
import Theorems.hex_a0.hex_ed.Thm_WeilConjectures_Etale_bijective_pullbackH_of_universalHomeo
import Theorems.hex_b1.hex_7e.Thm_WeilConjectures_Etale_subsingleton_H_of_comp_injective
import Theorems.hex_26.hex_89.Thm_WeilConjectures_Etale_subsingleton_H_of_isPushout
import Theorems.hex_57.hex_91.Thm_WeilConjectures_Etale_subsingleton_origin_of_normal
import Theorems.hex_d4.hex_6c.Thm_WeilConjectures_Etale_universalHomeo_specMap_tensorRight

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_milnor_of_normal`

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
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Vanishing on the Milnor fibre of the affine line from the normal case -/
theorem _root_.solution (ℓ : ℕ) (ν : ℕ) {A : Type} [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsNoetherianRing A]
    (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
    {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
    (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
    (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
    (hK : IsAlgOver (baseK t).hom) (Λ : Ab.{1}) (v : ℕ) (hN : NormalHHyp (ℓ ^ (ν + 1)) Λ v) :
    Subsingleton (SmallEtaleCohomology (Spec (milnorRing t (piA1 A) a))
      (const (Spec (milnorRing t (piA1 A) a)) Λ) v) := by
  apply subsingleton_H_of_isPushout _ _ _ _ (milnor_isPushout t (piA1 A) a) Λ v
  rw [baseA_piA1_eq a]
  obtain ⟨A₁, _, _, _, _, K₁, _, _, _, _, t₁, halg, -, hℓA, hNag, χ, lam, hχ⟩ :=
    exists_originData ℓ hA hℓ t a ha₁ ha₂ hK
  have hnA : IsUnit ((ℓ ^ (ν + 1) : ℕ) : A₁) := by rw [Nat.cast_pow]; exact hℓA.pow _
  have hW := subsingleton_origin_of_normal _ Λ v A₁ K₁ t₁ halg hnA hNag hN
  letI : Algebra A (OSh a) := (baseOSh a).toAlgebra; letI : Algebra A K := (baseK t).hom.toAlgebra
  letI := (tBase A₁ (maximalIdeal A₁)).toAlgebra; letI := t₁.toAlgebra
  obtain ⟨h1, h2, h3⟩ := universalHomeo_specMap_tensorRight (OSh a) (baseK t).hom K₁
  have hc : CommRingCat.ofHom χ ≫ CommRingCat.ofHom lam =
      CommRingCat.ofHom (tensorRight (OSh a) (baseK t).hom K₁) := by
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ hχ x)
  refine subsingleton_H_of_comp_injective (Spec.map (CommRingCat.ofHom lam))
    (Spec.map (CommRingCat.ofHom χ)) Λ v ?_ hW
  rw [← Spec.map_comp, hc]
  exact (bijective_pullbackH_of_universalHomeo _ Λ v).1

end WeilConjectures.Etale
end

end

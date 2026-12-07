-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_levelSections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:09.43094+00:00
-- url     : https://prove2.me/submissions/a7a021b6-5b0b-4ace-99b3-ec5b2ffb3490

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Theorems.hex_a8.hex_7c.Thm_WeilConjectures_Etale_bijective_appTop_of_isOpenImmersion
import Theorems.hex_e5.hex_e3.Thm_WeilConjectures_Etale_bijective_comp_commRingCat
import Theorems.hex_70.hex_dc.Thm_WeilConjectures_Etale_bijective_restrict_congr
import Theorems.hex_33.hex_2f.Thm_WeilConjectures_Etale_henselian_sections_restrict_bijective_of_codimTwo

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_levelSections`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open WeilConjectures.Etale.FormalCoverTrivializations

namespace WeilConjectures.Etale

/-- $\Gamma(\hat U_m,\mathcal O)=A[[t]]/(t^{m+1})$ -/
theorem _root_.solution (A : Type) [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A) (tc : TruncationComparison A V eC) (m : ℕ) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection (completedOpen A V eC) m).appTop) := by
  let R := Polynomial.henselianOrigin A
  let T := Polynomial.henselianPowerQuotient A (m + 1)
  let g : Spec (.of T) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Polynomial.henselianPowerIdeal A (m + 1))))
  let O := originalOpen A V
  let snd := pullback.snd O.ι g
  have hO : g ⁻¹ᵁ O = (Spec.map (CommRingCat.ofHom (algebraMap A T))) ⁻¹ᵁ
      (V : (Spec (.of A)).Opens) := by
    have : g ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)) =
        Spec.map (CommRingCat.ofHom (algebraMap A T)) := by
      rw [← Spec.map_comp]; rfl
    rw [← this]; rfl
  have hr : snd.opensRange = (Spec.map (CommRingCat.ofHom (algebraMap A T))) ⁻¹ᵁ
      (V : (Spec (.of A)).Opens) := by
    rw [Scheme.Hom.opensRange_pullbackSnd, Scheme.Opens.opensRange_ι, hO]
  have h210 := (henselian_sections_restrict_bijective_of_codimTwo A V hV).2.2 m
  have hsnd : Function.Bijective snd.appTop :=
    bijective_appTop_of_isOpenImmersion snd (bijective_restrict_congr hr h210)
  let ρ := (tc.ring m).toCommRingCatIso
  have hlqp : levelQuotientProjection (completedOpen A V eC) m =
      (tc.base m).hom ≫ snd ≫ Spec.map ρ.inv := by
    have hb := tc.base_quotient m
    have hρ : Spec.map ρ.hom ≫ Spec.map ρ.inv = 𝟙 _ := by
      rw [← Spec.map_comp, ρ.inv_hom_id, Spec.map_id]
    calc levelQuotientProjection (completedOpen A V eC) m
        = levelQuotientProjection (completedOpen A V eC) m ≫ Spec.map ρ.hom ≫ Spec.map ρ.inv := by
          rw [hρ, Category.comp_id]
      _ = (tc.base m).hom ≫ snd ≫ Spec.map ρ.inv := by
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ Spec.map ρ.inv) hb.symm
  rw [hlqp, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  haveI : IsIso (tc.base m).hom.appTop := inferInstanceAs (IsIso ((tc.base m).hom.app ⊤))
  haveI : IsIso (Spec.map ρ.inv).appTop := inferInstanceAs (IsIso ((Spec.map ρ.inv).app ⊤))
  refine bijective_comp_commRingCat _ _ (ConcreteCategory.bijective_of_isIso _) ?_
  refine bijective_comp_commRingCat _ _ ?_ (ConcreteCategory.bijective_of_isIso _)
  exact bijective_comp_commRingCat _ _ (ConcreteCategory.bijective_of_isIso _) hsnd

end WeilConjectures.Etale
end

end

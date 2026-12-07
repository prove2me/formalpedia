-- Prove2me | solution 1 for WeilConjectures.Etale.henselianOrigin_finiteEtale_sections_extension
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:12.961155+00:00
-- url     : https://prove2.me/submissions/842af3de-a612-4289-bd15-524c021a40ac

import Mathlib
import Theorems.hex_94.hex_c2.Thm_WeilConjectures_Etale_henselianOrigin_sections_restrict_bijective
import Theorems.hex_fc.hex_25.Thm_WeilConjectures_Etale_isIso_sectionBaseChange_of_flat
import Theorems.hex_84.hex_b6.Thm_WeilConjectures_Etale_isPullback_sectionCoverMap_of_restrict_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.henselianOrigin_finiteEtale_sections_extension`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- Finite étale covers of $V'$ are restrictions of $\operatorname{Spec}\Gamma$, compatibly with flat base change -/
theorem _root_.solution
    (A : Type) [hA : CommRing A] [hLocal : IsLocalRing A]
    [hNoeth : IsNoetherianRing A] [hDomain : IsDomain A]
    [hNormal : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let R := Polynomial.henselianOrigin A
    let q : Spec (.of R) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A R))
    let U := q ⁻¹ᵁ V
    ∀ {Vprime : Scheme.{0}} (π : Vprime ⟶ U.toScheme)
      [hFinite : IsFinite π] [hEtale : Etale π],
      let f := π ≫ U.ι
      IsPullback Vprime.toSpecΓ π (sectionCoverMap f) U.ι ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of R)) [hg : Flat g]
        [hT : IsLocallyNoetherian T] (W : T.affineOpens),
        IsIso (sectionBaseChange f (W.1.ι ≫ g)) := by
  intro R q U Vprime π hFinite hEtale f
  have hVc : IsCompact (V : Set (PrimeSpectrum A)) :=
    TopologicalSpace.NoetherianSpace.isCompact _
  have hUc : IsCompact (U : Set (Spec (.of R))) :=
    q.isCompact_preimage (U := (V : (Spec (.of A)).Opens)) hVc
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  have : CompactSpace Vprime := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace Vprime := quasiSeparatedSpace_of_quasiSeparated f
  refine ⟨isPullback_sectionCoverMap_of_restrict_bijective U hUc
    (henselianOrigin_sections_restrict_bijective A V hV) π, ?_⟩
  intro T g hg hT W
  exact isIso_sectionBaseChange_of_flat f g W

end WeilConjectures.Etale
end

end

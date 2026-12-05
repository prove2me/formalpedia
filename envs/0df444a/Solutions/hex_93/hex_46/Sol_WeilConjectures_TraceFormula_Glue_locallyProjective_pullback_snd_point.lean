-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_snd_point
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:41.288727+00:00
-- url     : https://prove2.me/submissions/e3852290-27ba-4cc8-bd9c-044d483e0db0

import Mathlib
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_snd_point`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Local projectivity is stable under base change to a point -/
theorem _root_.solution {κ : Type} [Field κ] {P V : Scheme.{0}} (fbar : P ⟶ V)
    (hproj : TraceFormula.Additivity.LocallyProjective κ fbar) {κ' : Type} [Field κ']
    (y : Spec (.of κ') ⟶ V) : TraceFormula.Additivity.LocallyProjective κ' (pullback.snd fbar y) := by
  have hsub : Subsingleton (Spec (.of κ')) := inferInstanceAs (Subsingleton (PrimeSpectrum κ'))
  obtain ⟨A, _, _, _, u, _, N, jP, _, ⟨a, ha⟩, hj⟩ := hproj (y (default : Spec (.of κ')))
  have hr : Set.range y ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩
    exact ⟨a, by rw [ha, Subsingleton.elim z default]⟩
  let y' := IsOpenImmersion.lift u y hr
  have hy' : y' ≫ u = y := IsOpenImmersion.lift_fac _ _ _
  let ψ := Spec.preimage y'
  let _ : Algebra A κ' := ψ.hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap A κ')) = y' := by
    change Spec.map (CommRingCat.ofHom ψ.hom) = y'
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hjπ : jP ≫ ProjSpace.π A N = pullback.fst u fbar := by
    rw [← TraceFormula.Additivity.PN.toSpec_eq_π]
    exact hj

  let q : pullback fbar y ⟶ pullback u fbar :=
    pullback.lift (pullback.snd fbar y ≫ y') (pullback.fst fbar y) (by
      rw [Category.assoc, hy']
      exact pullback.condition.symm)
  have hq1 : q ≫ pullback.fst u fbar = pullback.snd fbar y ≫ y' := pullback.lift_fst _ _ _
  have hq2 : q ≫ pullback.snd u fbar = pullback.fst fbar y := pullback.lift_snd _ _ _
  have hPA : IsPullback q (pullback.snd fbar y) (pullback.fst u fbar) y' := by
    refine IsPullback.of_right ?_ hq1 (IsPullback.of_hasPullback u fbar).flip
    rw [hq2, hy']
    exact IsPullback.of_hasPullback fbar y
  have hPN := ProjSpace.isPullback_map A κ' N
  rw [hψ] at hPN
  let m : pullback fbar y ⟶ TraceFormula.Additivity.PN κ' N :=
    hPN.lift (q ≫ jP) (pullback.snd fbar y) (by rw [Category.assoc, hjπ, hq1])
  have hm1 : m ≫ ProjSpace.map A κ' N = q ≫ jP := hPN.lift_fst _ _ _
  have hm2 : m ≫ ProjSpace.π κ' N = pullback.snd fbar y := hPN.lift_snd _ _ _
  have hsq : IsPullback q m jP (ProjSpace.map A κ' N) := by
    refine IsPullback.of_bot ?_ hm1.symm hPN
    rw [hm2, hjπ]
    exact hPA
  have : IsClosedImmersion m := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq
    inferInstance
  let c : pullback fbar y ⟶ pullback (ProjSpace.π κ' N) (𝟙 (Spec (.of κ'))) :=
    m ≫ inv (pullback.fst (ProjSpace.π κ' N) (𝟙 (Spec (.of κ'))))
  have hc : c ≫ pullback.snd (ProjSpace.π κ' N) (𝟙 (Spec (.of κ'))) = pullback.snd fbar y := by
    have h0 : inv (pullback.fst (ProjSpace.π κ' N) (𝟙 (Spec (.of κ')))) ≫
        pullback.snd (ProjSpace.π κ' N) (𝟙 (Spec (.of κ'))) = ProjSpace.π κ' N := by
      rw [IsIso.inv_comp_eq, ← Category.comp_id (pullback.snd _ _), ← pullback.condition]
    rw [Category.assoc, h0, hm2]
  have H := TraceFormula.ModEll.PNHc.locallyProjective_of_closed κ' (𝟙 (Spec (.of κ'))) N c
  rwa [hc] at H

end WeilConjectures.TraceFormula.Glue
end

end

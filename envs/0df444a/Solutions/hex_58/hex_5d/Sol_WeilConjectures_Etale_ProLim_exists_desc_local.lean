-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.exists_desc_local
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:14.795243+00:00
-- url     : https://prove2.me/submissions/3940488d-18eb-4aa6-9064-3c6b2af26c37

import Mathlib
import Definitions.hex_2a.hex_cb.Def_WeilConjectures_Etale_ProEtaleLimitLocalDescent
import Theorems.hex_62.hex_4a.Thm_WeilConjectures_Etale_ColimDescent_exists_standardEtalePair_lift_of_isColimit
import Theorems.hex_f5.hex_2e.Thm_WeilConjectures_Etale_ProLim_exists_standardEtale_nbhd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.exists_desc_local`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

universe u

section Scheme

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} [∀ i, IsAffine (D.obj i)]
  (c : Cone D) [IsAffine c.pt] {l : I} (Q : StandardEtalePair Γ(D.obj l, ⊤))

variable (P : StandardEtalePair Γ(c.pt, ⊤)) (hf : Q.f.map (ψl c).hom = P.f)
  (hg : Q.g.map (ψl c).hom = P.g)

end Scheme

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ i, IsAffine (D.obj i)] {c : Cone D}

/-- Étale schemes over a limit of affine schemes locally descend to a stage -/
theorem _root_.solution (hc : IsLimit c) {U : Scheme.{u}} (f : U ⟶ c.pt) [Etale f] (u : U) :
    ∃ (l : I) (V : Scheme.{u}) (_ : IsAffine V) (g : V ⟶ D.obj l) (_ : Etale g)
      (h : pullback g (c.π.app l) ⟶ U), h ≫ f = pullback.snd _ _ ∧ u ∈ Set.range h := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  obtain ⟨R, ι, hι, ⟨q0, hq0⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := u) trivial
  have e1 : ι ≫ f ≫ c.pt.isoSpec.hom = Spec.map (Spec.preimage (ι ≫ f ≫ c.pt.isoSpec.hom)) :=
    (Spec.map_preimage _).symm
  set φ := Spec.preimage (ι ≫ f ≫ c.pt.isoSpec.hom)
  have hφ : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (by rw [← e1]; infer_instance)
  obtain ⟨P, β, hβ, 𝔭, h𝔭, h𝔭q⟩ := exists_standardEtale_nbhd φ.hom hφ q0.asIdeal
  have hΓ := (nonempty_isColimit_Γ_mapCocone D c hc).some
  obtain ⟨i, Q, hf, hg⟩ := WeilConjectures.Etale.ColimDescent.exists_standardEtalePair_lift_of_isColimit hΓ P
  refine ⟨i.unop, _, inferInstance, vq Q, inferInstance,
    toP c Q P hf hg ≫ Spec.map (CommRingCat.ofHom β) ≫ ι, ?_, ?_⟩
  · rw [← cancel_mono c.pt.isoSpec.hom]
    simp only [Category.assoc]
    rw [e1, ← Spec.map_comp, toP, Category.assoc, ← Spec.map_comp, Scheme.isoSpec_hom,
      Scheme.toSpecΓ_naturality]
    congr 2
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
      hβ]
    exact pairLift_comp P _ _ _ _
  · refine ⟨secZ c Q P hf hg ⟨𝔭, h𝔭⟩, ?_⟩
    have key : secZ c Q P hf hg ≫ toP c Q P hf hg ≫ Spec.map (CommRingCat.ofHom β) ≫ ι =
        Spec.map (CommRingCat.ofHom β) ≫ ι := by
      rw [← Category.assoc, secZ_toP, Category.id_comp]
    rw [← Scheme.Hom.comp_apply, key, Scheme.Hom.comp_apply]
    have : (Spec.map (CommRingCat.ofHom β)) ⟨𝔭, h𝔭⟩ = q0 := PrimeSpectrum.ext h𝔭q
    rw [this, hq0]

end WeilConjectures.Etale.ProLim
end

end

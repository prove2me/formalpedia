-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.esurj0A48_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:30.858049+00:00
-- url     : https://prove2.me/submissions/00229d09-7617-4ac7-90ca-b8307db0b9a3

import Mathlib
import Definitions.hex_46.hex_f6.Def_WeilConjectures_TraceFormula_ProjESurjQuot

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.esurj0A48_of_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith

universe u

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  (φ : A →+* B) (hφ : Function.Surjective φ)

include hφ in

/-- The surjectivity property passes to quotients -/
theorem _root_.solution (h : ESurj0A48 A) : ESurj0A48 B := by
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  intro X f hf U₀ q₀ hq₀ hq₀'
  let φs : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom φ)
  have hcl : IsClosedImmersion φs := IsClosedImmersion.spec_of_surjective _ hφ
  let f' : X ⟶ Spec (CommRingCat.of A) := f ≫ φs
  have hf' : IsProper f' := by
    have : IsProper f := hf
    infer_instance
  have hP := (IsPullback.of_hasPullback f (ικ B)).paste_vert (isPullback_residue φ hφ)
  let Θ : fibre f ≅ fibre f' := hP.isoPullback
  have hΘι : Θ.hom ≫ fibreι f' = fibreι f := hP.isoPullback_hom_fst
  have : IsFinite q₀ := hq₀
  have : AlgebraicGeometry.Etale q₀ := hq₀'
  obtain ⟨U, p, hp, hp', e₀, he₀⟩ := h X f' hf' U₀ (q₀ ≫ Θ.hom) inferInstance inferInstance
  let m : pullback p (fibreι f) ⟶ pullback p (fibreι f') :=
    pullback.map p (fibreι f) p (fibreι f') (𝟙 U) Θ.hom (𝟙 X) (by simp) (by simp [hΘι])
  have hm : IsIso m := by
    dsimp only [m]
    infer_instance
  refine ⟨U, p, hp, hp', asIso m ≪≫ e₀, ?_⟩
  have h1 : e₀.hom ≫ q₀ = fibreMap f' p ≫ Θ.inv := by
    rw [← he₀, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change m ≫ e₀.hom ≫ q₀ = _
  rw [h1, fibreMap, fibreMap, pullback.lift_snd_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end WeilConjectures.TraceFormula.Proj
end

end

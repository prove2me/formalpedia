-- Prove2me | solution 1 for WeilConjectures.Etale.exists_locallyProjective_model_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:52.476669+00:00
-- url     : https://prove2.me/submissions/9455509d-058e-4dab-ae59-1c6ffb82f32b

import Mathlib
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_locallyProjective_model_of_affine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- A morphism from an affine scheme of finite type to an affine base has a locally projective model -/
theorem _root_.solution (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {X : Scheme.{0}} [IsAffine X] [TopologicalSpace.NoetherianSpace X]
    (g : X ⟶ Spec (.of A)) [LocallyOfFiniteType g] :
    ∃ c : Model g, LocallyProjective K c.p := by
  let g' : Spec Γ(X, ⊤) ⟶ Spec (.of A) := X.isoSpec.inv ≫ g
  let φ : CommRingCat.of A ⟶ Γ(X, ⊤) := Spec.preimage g'
  have hφ : Spec.map φ = g' := Spec.map_preimage g'
  have hft : φ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  letI : Algebra A Γ(X, ⊤) := φ.hom.toAlgebra
  haveI : Algebra.FiniteType A Γ(X, ⊤) := hft
  obtain ⟨m, ψ, hψ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hψ
  let ι : X ⟶ Spec (.of (MvPolynomial (Fin m) A)) := X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have hι : ι ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin m) A))) = g := by
    have hc : ψ.toRingHom.comp (algebraMap A (MvPolynomial (Fin m) A)) = φ.hom := by
      rw [← RingHom.algebraMap_toAlgebra φ.hom]
      exact ψ.comp_algebraMap
    simp only [ι, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_hom, hφ, g',
      Iso.hom_inv_id_assoc]
  let D := relativePolynomialModel K A m
  let i : X ⟶ D.P := ι ≫ D.j
  haveI : IsImmersion i := inferInstance
  haveI : QuasiCompact i := inferInstance
  refine ⟨⟨i.image, i.toImage, i.imageι ≫ D.p, ?_⟩, ?_⟩
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    simp only [i, Category.assoc, D.fac, hι]
  · exact WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed i.imageι
      (relativePolynomialModel_locallyProjective K A m)

end WeilConjectures.Etale
end

end

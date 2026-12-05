-- Prove2me | solution 1 for WeilConjectures.Etale.exists_compositeModel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:51.10317+00:00
-- url     : https://prove2.me/submissions/b138ec2a-8403-43fa-a884-db35823b0c2a

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_compositeModel`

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

/-- A model of $f$ induces a model of a chart over $f$ compatible with the standard model of affine space -/
theorem _root_.solution {K : Type} [Field K] (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (n : ℕ) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {f : X ⟶ Spec (.of A)}
    (c : Model f) (hc : LocallyProjective K c.p) [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType ((relativePolynomialModel K A n).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (x : X ⟶ Spec (.of (MvPolynomial (Fin n) A))) (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) = f) :
    ∃ cx : Model x, LocallyProjective K cx.p ∧ c.j ≫ c.p = ((cx.j ≫ cx.p) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p := by
  have hD := relativePolynomialModel_locallyProjective K A n
  have h : c.j ≫ c.p = (x ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p := by rw [c.fac, Category.assoc, (relativePolynomialModel K A n).fac, hx]
  let G := lerayCompactificationGraph (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p (relativePolynomialModel K A n).j (relativePolynomialModel K A n).p x hc hD h
  obtain ⟨v, hv, -, hv₂⟩ := G.exists_open_model
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have e : (relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) := by rw [reassoc_of% (relativePolynomialModel K A n).fac]
  have : LocallyOfFiniteType ((relativePolynomialModel K A n).j ≫ (relativePolynomialModel K A n).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := by rw [e]; infer_instance
  have hP : LocallyProjective K (pullback.snd G.b (relativePolynomialModel K A n).j) := by
    have h1 := WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst (relativePolynomialModel K A n).j G.b ((relativePolynomialModel K A n).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) G.rightProjective
    have h2 := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed (pullbackSymmetry G.b (relativePolynomialModel K A n).j).hom h1
    simpa only [pullbackSymmetry_hom_comp_fst] using h2
  have : IsProper (pullback.snd G.b (relativePolynomialModel K A n).j) := MorphismProperty.pullback_snd _ _ inferInstance
  refine ⟨{ P := pullback G.b (relativePolynomialModel K A n).j, j := v, p := pullback.snd G.b (relativePolynomialModel K A n).j, fac := hv₂ }, hP, ?_⟩
  change c.j ≫ c.p = ((v ≫ pullback.snd G.b (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p
  rw [hv₂]; exact h

end WeilConjectures.Etale
end

end

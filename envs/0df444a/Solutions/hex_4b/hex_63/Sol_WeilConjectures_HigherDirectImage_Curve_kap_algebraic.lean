-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.kap_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:28:56.295162+00:00
-- url     : https://prove2.me/submissions/4323c434-df0e-4132-b8e0-8931aea9983e

import Mathlib
import Definitions.hex_55.hex_db.Def_WeilConjectures_HigherDirectImage_CurveAlg
import Theorems.hex_bf.hex_e7.Thm_WeilConjectures_HigherDirectImage_Curve_exists_poly_of_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.kap_algebraic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type}
  [CommRing A]
  {Ω Ω' : Type}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']
  {t : Spec (.of Ω') ⟶ Spec (.of A)}

variable (t) in

/-- The residue field of $O^{sh}_{\bar t}$ is algebraic over $A$ -/
theorem _root_.solution (y : kap t) :
    ∃ q : A[X], q.map (phiKap t) ≠ 0 ∧ (q.map (phiKap t)).eval y = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨R, g, _, ψ, h, r, rfl⟩ := exists_ιR t z
  let γ : CommRingCat.of A ⟶ R := Spec.preimage g
  let : Algebra A R := γ.hom.toAlgebra
  have hgE : Etale (Spec.map γ) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.Etale A R :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hgE)
  have hγ : γ ≫ ιR t R g ψ h = CommRingCat.ofHom (algebraMap A (OSh t)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, P1BaseChange.specMap_algebraMap_OSh]
    exact Sp.sigR_tc t R g ψ h
  let θ : R →+* kap t := (algebraMap (OSh t) (kap t)).comp (ιR t R g ψ h).hom
  have hθ : θ.comp (algebraMap A R) = phiKap t := by
    ext a
    change algebraMap (OSh t) (kap t) ((ιR t R g ψ h).hom (γ.hom a)) =
      algebraMap (OSh t) (kap t) (algebraMap A (OSh t) a)
    rw [← CommRingCat.comp_apply, hγ]
    rfl
  obtain ⟨q, hq, hqr⟩ := exists_poly_of_etale (A := A) θ r
  rw [hθ] at hq hqr
  exact ⟨q, hq, hqr⟩

end WeilConjectures.HigherDirectImage.Curve
end

end

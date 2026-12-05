-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.span_germ_secBC_eq_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:10.132718+00:00
-- url     : https://prove2.me/submissions/0dbaae40-cbb2-4208-8561-62c28870235d

import Mathlib
import Definitions.hex_0f.hex_da.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy1
import Theorems.hex_99.hex_dc.Thm_WeilConjectures_HigherDirectImage_Curve_ker_secEval_bc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.span_germ_secBC_eq_maximalIdeal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section BC

variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

/-- The pulled-back equation is a uniformizer -/
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    Ideal.span {Y.presheaf.germ (g ⁻¹ᵁ V) _ (secBCPt_mem hσ hP hσV) (g.app V t)} =
      maximalIdeal (Y.presheaf.stalk (secBCPt hσ hP)) := by
  have hker := ker_secEval_bc hσ hP hV hσV ht
  have hW := isAffineOpen_preimage_bc hP hV
  set x := secBCPt hσ hP
  have hx := secBCPt_mem hσ hP hσV
  set ψ := secEval (secBC hσ hP) (g ⁻¹ᵁ V) (top_le_secBC hσ hP hσV)
  have hnu : ∀ s, ¬ IsUnit (Y.presheaf.germ (g ⁻¹ᵁ V) x hx s) ↔ s ∈ Ideal.span {g.app V t} := by
    intro s
    rw [isUnit_germ_secBCPt_iff hσ hP hσV, not_not, ← hker, RingHom.mem_ker]
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hnu _).2 (Ideal.mem_span_singleton_self _)
  · intro a ha
    let _ : Algebra Γ(Y, g ⁻¹ᵁ V) (Y.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨x, hx⟩
    have hloc : IsLocalization (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (Y.presheaf.stalk x) := hW.isLocalization_stalk ⟨x, hx⟩
    have halg : ∀ f, algebraMap Γ(Y, g ⁻¹ᵁ V) (Y.presheaf.stalk x) f =
        Y.presheaf.germ (g ⁻¹ᵁ V) x hx f := fun _ ↦ rfl
    obtain ⟨⟨s, u⟩, rfl⟩ := IsLocalization.mk'_surjective
      (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl a
    dsimp only at ha ⊢
    have hs : IsLocalization.mk' (Y.presheaf.stalk x) s u * algebraMap _ _ (u : Γ(Y, g ⁻¹ᵁ V)) =
        Y.presheaf.germ (g ⁻¹ᵁ V) x hx s := by
      rw [IsLocalization.mk'_spec, halg]
    have hsm : s ∈ Ideal.span {g.app V t} := by
      rw [← hnu, ← hs]
      exact fun h ↦ (IsLocalRing.mem_maximalIdeal _).1 (Ideal.mul_mem_right _ _ ha) h
    rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units _ u), hs]
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hsm
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end BC

end WeilConjectures.HigherDirectImage.Curve
end

end

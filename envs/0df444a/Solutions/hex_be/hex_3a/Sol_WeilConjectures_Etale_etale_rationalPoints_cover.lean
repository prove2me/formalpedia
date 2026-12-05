-- Prove2me | solution 1 for WeilConjectures.Etale.etale_rationalPoints_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:48.950197+00:00
-- url     : https://prove2.me/submissions/9f40008f-5786-4ff1-a4c0-084e5f234714

import Mathlib
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel
import Theorems.hex_08.hex_88.Thm_WeilConjectures_Etale_exists_finset_closedPoints_cover
import Theorems.hex_ab.hex_04.Thm_WeilConjectures_Etale_exists_openPoint_isIso_of_smoothOfRelativeDimension_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_rationalPoints_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- An étale algebra over an algebraically closed field is covered by finitely many rational points -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hB : Etale (Spec.map (CommRingCat.ofHom (algebraMap K B)))) (e : ℕ) :
    ∃ (n : ℕ) (χ : Fin n → (B →ₐ[K] K)),
      (∀ k, IsOpenImmersion (Spec.map (CommRingCat.ofHom (χ k).toRingHom))) ∧
      (∀ x : Spec (.of B), ∃ k, x ∈ Set.range (Spec.map (CommRingCat.ofHom (χ k).toRingHom)).base) ∧
      (∀ k, IsOpenImmersion (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))) ∧
      ∀ y : Spec (.of (MvPolynomial (Fin e) B)), ∃ k,
        y ∈ Set.range (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom))).base := by
  set f := Spec.map (CommRingCat.ofHom (algebraMap K B)) with hf
  have : SmoothOfRelativeDimension 0 f := (Etale.iff_smoothOfRelativeDimension_zero (f := f)).mp hB
  have : LocallyOfFiniteType f := by
    rw [hf, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have key : ∀ x : Spec (.of B), ∃ χ : B →ₐ[K] K,
      IsOpenImmersion (Spec.map (CommRingCat.ofHom χ.toRingHom)) ∧
        x ∈ Set.range (Spec.map (CommRingCat.ofHom χ.toRingHom)).base := by
    intro x
    obtain ⟨W, ι, hι, hx, hiso⟩ := exists_openPoint_isIso_of_smoothOfRelativeDimension_zero f x
    let σ : Spec (.of K) ⟶ Spec (.of B) := inv (ι ≫ f) ≫ ι
    have hσf : σ ≫ f = 𝟙 _ := by simp [σ]
    let g : CommRingCat.of B ⟶ CommRingCat.of K := Spec.preimage σ
    have hg : Spec.map g = σ := Spec.map_preimage σ
    have hgK : CommRingCat.ofHom (algebraMap K B) ≫ g = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hg, ← hf, hσf, Spec.map_id]
    let χ : B →ₐ[K] K :=
      { g.hom with
        commutes' := fun r => by
          have h := congrArg (fun φ : CommRingCat.of K ⟶ CommRingCat.of K => φ.hom r) hgK
          simpa using h }
    have hχ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ := by
      rw [← hg]
      rfl
    refine ⟨χ, ?_, ?_⟩
    · rw [hχ]
      infer_instance
    · rw [hχ]
      obtain ⟨w, rfl⟩ := hx
      refine ⟨(ι ≫ f).base w, ?_⟩
      have h : (ι ≫ f) ≫ σ = ι := by simp [σ]
      conv_rhs => rw [← h]
      rfl
  choose χx hχo hχr using key
  let O : Spec (.of B) → Set (Spec (.of B)) := fun x =>
    Set.range (Spec.map (CommRingCat.ofHom (χx x).toRingHom)).base
  have hO : ∀ x, IsClosed ({x} : Set (Spec (.of B))) → IsOpen (O x) ∧ x ∈ O x := fun x _ =>
    ⟨(Spec.map (CommRingCat.ofHom (χx x).toRingHom)).isOpenEmbedding.isOpen_range, hχr x⟩
  obtain ⟨s, -, hscov⟩ := exists_finset_closedPoints_cover f O hO
  let χ : Fin s.card → (B →ₐ[K] K) := fun k => χx (s.equivFin.symm k)
  have hcov : ∀ x : Spec (.of B), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (χ k).toRingHom)).base := by
    intro y
    obtain ⟨x, hxs, hy⟩ := hscov y
    refine ⟨s.equivFin ⟨x, hxs⟩, ?_⟩
    simpa [χ, O] using hy
  have sq : ∀ k, IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) (χ k).toRingHom)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin e) K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : B →+* MvPolynomial (Fin e) B)))
      (Spec.map (CommRingCat.ofHom (χ k).toRingHom)) := fun k =>
    WeilConjectures.PoincareDuality.TraceFK.polynomialBaseChange_isPullback (.of B) (.of K)
      (CommRingCat.ofHom (χ k).toRingHom) e
  refine ⟨s.card, χ, fun k => hχo _, hcov, fun k => ?_, fun y => ?_⟩
  · have := hχo (s.equivFin.symm k)
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) (sq k).flip this
  · let πB := Spec.map (CommRingCat.ofHom (MvPolynomial.C : B →+* MvPolynomial (Fin e) B))
    obtain ⟨k, z, hz⟩ := hcov (πB.base y)
    obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
    refine ⟨k, (sq k).isoPullback.inv.base w, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
    exact hw1

end WeilConjectures.Etale
end

end

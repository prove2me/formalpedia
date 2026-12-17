-- Prove2me | solution 1 for GlobalTheory.LogKSDiv.isUnit_det_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:47:05.57362+00:00
-- url     : https://prove2.me/submissions/4368883d-c8ca-421e-87e2-61ccac2cfd0a

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
noncomputable section
open IsLocalRing

theorem solution (k A : Type) [CommRing k] [CommRing A] [Algebra k A] {N : ℕ} (g : Fin N → A)
    (bΩ : Module.Basis (Fin N) A Ω[A⁄k]) (hg : ∀ i, bΩ i = KaehlerDifferential.D k A (g i))
    (δ : Fin N → Derivation k A A) (hδ : Submodule.span A (Set.range δ) = ⊤) :
    IsUnit (Matrix.of fun i j => δ j (g i)).det := by
  classical
  let E := KaehlerDifferential.linearMapEquivDerivation k A (M := A)
  have hE : ∀ (φ : Ω[A⁄k] →ₗ[A] A) (a : A), E φ a = φ (KaehlerDifferential.D k A a) := by
    intro φ a; rfl
  have hc : ∀ a : Fin N, ∃ c : Fin N → A, ∑ j, c j • δ j = E (bΩ.coord a) := by
    intro a
    have : E (bΩ.coord a) ∈ Submodule.span A (Set.range δ) := by rw [hδ]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun A).1 this
  choose C hC using hc
  have hl : ∀ a : Fin N, ∑ j, C a j • E.symm (δ j) = bΩ.coord a := by
    intro a
    have := congrArg E.symm (hC a)
    simpa [map_sum, map_smul] using this
  have hev : ∀ j b, E.symm (δ j) (bΩ b) = δ j (g b) := by
    intro j b
    rw [hg b, ← hE, LinearEquiv.apply_symm_apply]
  have hCM : Matrix.of C * (Matrix.of fun i j => δ j (g i)).transpose = 1 := by
    refine Matrix.ext (fun a b => ?_)
    have h1 := congrArg (fun φ : Ω[A⁄k] →ₗ[A] A => φ (bΩ b)) (hl a)
    rw [LinearMap.sum_apply] at h1
    simp only [LinearMap.smul_apply, hev, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply] at h1
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [h1]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  have hdet := congrArg Matrix.det hCM
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hdet)


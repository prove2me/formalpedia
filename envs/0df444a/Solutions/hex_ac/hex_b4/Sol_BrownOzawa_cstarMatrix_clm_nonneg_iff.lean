-- Prove2me | solution 1 for BrownOzawa.cstarMatrix_clm_nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T11:12:58.512694+00:00
-- url     : https://prove2.me/submissions/f8b9dd4b-b627-4391-965e-78aa07ee56c1

import Definitions.hex_fe.hex_6d.Def_BrownOzawa_BlockOperator
import Mathlib

/-!
# Positivity in `Mₙ(𝔹(H))` through `𝔹(Hⁿ)`

A matrix `T ∈ Mₙ(𝔹(H))` acts on `Hⁿ = H ⊕ ⋯ ⊕ H` by `(T ξ)ₚ = ∑_q T_pq ξ_q`. This gives an
injective ⋆-homomorphism `Mₙ(𝔹(H)) → 𝔹(Hⁿ)` (`BrownOzawa.blockHom`). Injective ⋆-homomorphisms
between C⋆-algebras are order embeddings, so

`BrownOzawa.cstarMatrix_clm_nonneg_iff`: `T ≥ 0 ↔ ∑_{p,q} ⟪ξ_p, T_pq ξ_q⟫ ≥ 0` for all `ξ ∈ Hⁿ`.

This is how positivity of operator matrices is checked in the proof of Arveson's extension
theorem, where the matrices are only known through their quadratic forms.
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]













lemma blockHom_injective (n : ℕ) : Function.Injective (blockHom (H := H) n) := by
  intro S T h
  refine CStarMatrix.ext fun p q => ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun U : Hn H n →L[ℂ] Hn H n => U (PiLp.single 2 q v) p) h
  simp only [blockHom_apply, blockOp_apply] at this
  simpa [PiLp.single_apply, Pi.single_apply, apply_ite] using this





/-- An injective unital ⋆-homomorphism of C⋆-algebras preserves the real spectrum of
self-adjoint elements. -/
lemma spectrum_map_of_injective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Function.Injective φ) {a : A} (ha : IsSelfAdjoint a) :
    spectrum ℝ (φ a) = spectrum ℝ a := by
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun a => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ a
  have h_spec := AlgHom.spectrum_apply_subset ((φ : A →⋆ₐ[ℂ] B).restrictScalars ℝ) a
  refine Set.eq_of_subset_of_subset h_spec fun x hx => ?_
  by_contra hx'
  obtain ⟨f, h_eqOn, h_eqOn_x, -⟩ := exists_continuous_zero_one_of_isClosed
    (spectrum.isCompact (𝕜 := ℝ) (φ a)).isClosed (isClosed_singleton (x := x)) <| by simpa
  suffices φ (cfc f a) = 0 by
    rw [map_eq_zero_iff φ hφ, ← cfc_zero ℝ a, cfc_eq_cfc_iff_eqOn] at this
    exact zero_ne_one <| calc
      0 = f x := (this hx).symm
      _ = 1 := h_eqOn_x <| Set.mem_singleton x
  calc φ (cfc f a) = cfc f (φ a) := StarAlgHomClass.map_cfc (S := ℂ) φ f a
    _ = cfc (0 : ℝ → ℝ) (φ a) := cfc_congr h_eqOn
    _ = 0 := by simp

/-- An injective unital ⋆-homomorphism of C⋆-algebras reflects positivity. -/
lemma nonneg_of_map_nonneg {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Function.Injective φ) {a : A} (h : 0 ≤ φ a) : 0 ≤ a := by
  have ha : IsSelfAdjoint a := by
    refine hφ ?_
    rw [map_star]
    exact h.isSelfAdjoint.star_eq
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) a ha,
    ← spectrum_map_of_injective φ hφ ha]
  exact (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (φ a) h.isSelfAdjoint).mp h

end BrownOzawa
end

/-!
# Positivity in `Mₙ(𝔹(H))` through `𝔹(Hⁿ)`

A matrix `T ∈ Mₙ(𝔹(H))` acts on `Hⁿ = H ⊕ ⋯ ⊕ H` by `(T ξ)ₚ = ∑_q T_pq ξ_q`. This gives an
injective ⋆-homomorphism `Mₙ(𝔹(H)) → 𝔹(Hⁿ)` (`BrownOzawa.blockHom`). Injective ⋆-homomorphisms
between C⋆-algebras are order embeddings, so

`BrownOzawa.cstarMatrix_clm_nonneg_iff`: `T ≥ 0 ↔ ∑_{p,q} ⟪ξ_p, T_pq ξ_q⟫ ≥ 0` for all `ξ ∈ Hⁿ`.

This is how positivity of operator matrices is checked in the proof of Arveson's extension
theorem, where the matrices are only known through their quadratic forms.
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

noncomputable section

section
open BrownOzawa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem solution {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    0 ≤ T ↔ ∀ ξ : Fin n → H, 0 ≤ ∑ p, ∑ q, ⟪ξ p, T p q (ξ q)⟫_ℂ := by
  have e : ∀ x : Hn H n, ⟪blockHom (H := H) n T x, x⟫_ℂ =
      starRingEnd ℂ (∑ p, ∑ q, ⟪x p, T p q (x q)⟫_ℂ) := fun x => by
    rw [← inner_blockOp, inner_conj_symm]; rfl
  have key : ∀ z : ℂ, ((((starRingEnd ℂ z).re : ℝ) : ℂ) = starRingEnd ℂ z ∧
      0 ≤ (starRingEnd ℂ z).re) ↔ 0 ≤ z := fun z => by
    rw [Complex.le_def, Complex.conj_re]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h2, ?_⟩
      have := congrArg Complex.im h1
      simp only [Complex.ofReal_im, Complex.conj_im] at this
      simp only [Complex.zero_im]
      linarith
    · rintro ⟨h1, h2⟩
      simp only [Complex.zero_re, Complex.zero_im] at h1 h2
      refine ⟨Complex.ext (by simp) (by simp [← h2]), h1⟩
  have hiff : 0 ≤ T ↔ 0 ≤ blockHom (H := H) n T :=
    ⟨fun h => map_nonneg (blockHom (H := H) n) h,
      fun h => nonneg_of_map_nonneg (blockHomU (H := H) n) (blockHom_injective n) h⟩
  rw [hiff, nonneg_iff_isPositive, isPositive_iff_complex]
  simp only [e]
  have key' : ∀ z : ℂ, ((RCLike.re (starRingEnd ℂ z) : ℂ) = starRingEnd ℂ z ∧
      0 ≤ RCLike.re (starRingEnd ℂ z)) ↔ 0 ≤ z := key
  simp only [key']
  constructor
  · intro h ξ
    simpa using h (WithLp.toLp 2 ξ)
  · intro h x
    exact h x

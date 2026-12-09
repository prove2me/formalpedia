-- Prove2me | solution 1 for DiazModulus.mul_eq_zero_of_isotropic_eigenvector_of_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:29.64393+00:00
-- url     : https://prove2.me/submissions/45d049d6-7ae2-4e8d-afed-dd3bb7aef0c5

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 7, first fact: `ιπ₀ = 0`. -/
theorem mul_eq_zero_of_isotropic_eigenvector_of_mul_mem {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k) (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0)
    (B : Subalgebra k A) (ι π : A) (hι0 : ψ₀ ι = 0) (hιB : ∀ y ∈ B, ∃ c : k, ι * y = c • ι)
    (hπ : ∀ y : A, π * y ∈ B) :
    ι * π = 0 := by
  apply hψ₀
  intro y
  obtain ⟨c, hc⟩ := hιB (π * y) (hπ y)
  rw [mul_assoc, hc, map_smul, hι0, smul_zero]

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k) (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0)
    (B : Subalgebra k A) (ι π : A) (hι0 : ψ₀ ι = 0) (hιB : ∀ y ∈ B, ∃ c : k, ι * y = c • ι)
    (hπ : ∀ y : A, π * y ∈ B) :
    ι * π = 0 :=
  DiazModulus.mul_eq_zero_of_isotropic_eigenvector_of_mul_mem ψ₀ hψ₀ B ι π hι0 hιB hπ

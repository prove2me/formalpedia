-- Prove2me | solution 1 for DiazModulus.exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:18.38533+00:00
-- url     : https://prove2.me/submissions/b4a45bba-929b-4a01-803d-7f62bbe1109b

import Mathlib
import Theorems.hex_8b.hex_2b.Thm_DiazModulus_exists_codim_two_ideal_of_finrank_sq_eq_succ
import Theorems.hex_ae.hex_26.Thm_DiazModulus_finrank_add_finrank_le_of_trace_form_orthogonal

open Polynomial

namespace DiazModulus

/-- Step 6 (algebra): `ρ = 2c`, `dim S = c`, `dim S² = c + 1`, `S³ ≠ S²` force `B = k[S]` of
codimension `c − 2`, and Lemma K's `I` (dim `c − 2`) with `IB ⊆ I`. -/
theorem exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (c : ℕ) (ψ₀ : A →ₗ[k] k) (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0)
    (S : Submodule k A) (h1 : (1 : A) ∈ S) (hψS : ∀ s ∈ S * S, ψ₀ s = 0)
    (hA : Module.finrank k A = 2 * c) (hS : Module.finrank k S = c)
    (h2 : Module.finrank k ↥(S * S) = c + 1) (h3 : S * S * S ≠ S * S) :
    ∃ B : Subalgebra k A, S ≤ Subalgebra.toSubmodule B ∧
      Module.finrank k A = Module.finrank k B + (c - 2) ∧
      ∃ I : Submodule k A, I ≤ S ∧ Module.finrank k I + 2 = c ∧
        ∀ x ∈ I, ∀ y ∈ B, x * y ∈ I := by
  obtain ⟨I, hIS, hId, hIB, hBd⟩ := exists_codim_two_ideal_of_finrank_sq_eq_succ S h1 (by omega) h3
  set B := Algebra.adjoin k (S : Set A)
  have horth := finrank_add_finrank_le_of_trace_form_orthogonal ψ₀ hψ₀ I (Subalgebra.toSubmodule B) (fun x hx y hy => by
    apply hψS
    have hxy : x * y ∈ S := hIS (hIB x hx y hy)
    simpa using Submodule.mul_mem_mul hxy h1)
  have hBs : Module.finrank k (Subalgebra.toSubmodule B) = Module.finrank k B := rfl
  refine ⟨B, fun x hx => Algebra.subset_adjoin hx, by omega, I, hIS, by omega, hIB⟩

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (c : ℕ) (ψ₀ : A →ₗ[k] k) (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0)
    (S : Submodule k A) (h1 : (1 : A) ∈ S) (hψS : ∀ s ∈ S * S, ψ₀ s = 0)
    (hA : Module.finrank k A = 2 * c) (hS : Module.finrank k S = c)
    (h2 : Module.finrank k ↥(S * S) = c + 1) (h3 : S * S * S ≠ S * S) :
    ∃ B : Subalgebra k A, S ≤ Subalgebra.toSubmodule B ∧
      Module.finrank k A = Module.finrank k B + (c - 2) ∧
      ∃ I : Submodule k A, I ≤ S ∧ Module.finrank k I + 2 = c ∧
        ∀ x ∈ I, ∀ y ∈ B, x * y ∈ I :=
  DiazModulus.exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ c ψ₀ hψ₀ S h1 hψS hA hS h2 h3

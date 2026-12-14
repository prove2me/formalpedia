-- Prove2me | solution 1 for POLY.Polynomial.exists_forall_eval_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:20:11.794253+00:00
-- url     : https://prove2.me/submissions/91c32721-1fb7-42d8-ab0e-23ef76deb8e3

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Theorems.hex_59.hex_ba.Thm_POLY_Polynomial_exists_sub_mem_and_eval_mem_pow

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Hensel lifting along a parameter

Algebraic tools for the `𝔭`-adic proof of Hilbert's irreducibility theorem
(`POLY.Irreducibility.HilbertIntegral`).

Let `O` be a commutative ring, `𝔭` a maximal ideal of `O`, `G(t, y) ∈ O[t][y]`, and `r` a simple
root of `G(t₁, y)` modulo `𝔭`. Newton's iteration in the ring `O[u]` with respect to the ideal
`(𝔭, u)` produces a polynomial `B(u)` with `G(t₁ + u, B(u)) ≡ 0` modulo `(𝔭, u)^K`. For
`q ∈ 𝔭` and `s ∈ O` the root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` is therefore congruent
modulo `𝔭^K` to `B(q s) ≡ ∑_{k < K} b_k q^k s^k`, a polynomial of degree less than `K` in `s`.
A matrix whose last column is congruent modulo an ideal to a combination of the other columns
has its determinant in that ideal.

## Main results

* `POLY.Polynomial.exists_sub_mem_and_eval_mem_pow`: Newton's iteration modulo powers of an
  ideal.
* `POLY.Polynomial.sub_mem_pow_of_eval_mem_pow`: uniqueness of a simple root modulo `𝔭^n`.
* `POLY.Polynomial.exists_forall_eval_mem_pow`: Newton's iteration along a parameter.
* `POLY.Polynomial.exists_forall_sub_sum_mem_pow`: the roots of `G(t₁ + q s, y)` in the residue
  class of a simple root of `G(t₁, y)` modulo `𝔭` are congruent modulo `𝔭^K` to the values of a
  polynomial of degree less than `K` in `s`.
* `POLY.Matrix.det_mem_of_forall_sub_sum_mem`: the determinant criterion.
-/


open Polynomial
open scoped Matrix

namespace POLY

namespace Polynomial





/-- A ring homomorphism commutes with evaluation of polynomials. -/
private theorem map_eval_eq {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p : A[X])
    (x : A) : φ (p.eval x) = (p.map φ).eval (φ x) := by
  rw [eval_map, eval₂_hom]





/-- **Newton's iteration along a parameter.** If `r` is a simple root of `G(t₁, y)` modulo a
maximal ideal `𝔭` and `q ∈ 𝔭`, there is a polynomial `B` with `B(q s) ≡ r (mod 𝔭)` and
`G(t₁ + q s, B(q s)) ∈ 𝔭^K` for all `s`. -/
theorem _root_.solution {O : Type*} [CommRing O] {P : Ideal O} [P.IsMaximal]
    (G : O[X][X]) {t₁ q r : O} (hq : q ∈ P) (hr : (G.map (evalRingHom t₁)).eval r ∈ P)
    (hr' : (G.derivative.map (evalRingHom t₁)).eval r ∉ P) (K : ℕ) :
    ∃ B : O[X], ∀ s : O, B.eval (q * s) - r ∈ P ∧
      (G.map (evalRingHom (t₁ + q * s))).eval (B.eval (q * s)) ∈ P ^ K := by
  set π := Ideal.Quotient.mk P
  set τ : O[X] →+* O[X] := eval₂RingHom C (X + C t₁)
  set χ : O[X] →+* O ⧸ P := π.comp (evalRingHom 0)
  set J := RingHom.ker χ
  have hχτ : χ.comp τ = π.comp (evalRingHom t₁) := by
    refine _root_.Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;> simp [χ, τ]
  have key : ∀ (F : O[X][X]) (b : O[X]),
      χ ((F.map τ).eval b) = π ((F.map (evalRingHom t₁)).eval (b.eval 0)) := fun F b ↦ by
    rw [map_eval_eq, map_map, hχτ, ← map_map, map_eval_eq π]
    rfl
  let := Ideal.Quotient.field P
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, π w₀ = (π ((G.derivative.map (evalRingHom t₁)).eval r))⁻¹ :=
    Ideal.Quotient.mk_surjective _
  have hu : π ((G.derivative.map (evalRingHom t₁)).eval r) ≠ 0 :=
    fun h ↦ hr' (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨B, hB, hHB⟩ := POLY.Polynomial.exists_sub_mem_and_eval_mem_pow (J := J)
    (f := G.map τ) (b₀ := C r) (w := C w₀)
    (by rw [RingHom.mem_ker, key]; simpa using Ideal.Quotient.eq_zero_iff_mem.2 hr)
    (by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, derivative_map, key]
      simp only [χ, RingHom.comp_apply, coe_evalRingHom, eval_C]
      rw [hw₀, inv_mul_cancel₀ hu, sub_self]) K
  refine ⟨B, fun s ↦ ?_⟩
  set ε := evalRingHom (q * s)
  have hπε : π.comp ε = χ := by
    refine _root_.Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [χ, ε]
    · simpa [χ, ε] using Ideal.Quotient.eq_zero_iff_mem.2 (P.mul_mem_right s hq)
  have hετ : ε.comp τ = evalRingHom (t₁ + q * s) := by
    refine _root_.Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;> simp [ε, τ, add_comm]
  have hJ : Ideal.map ε J ≤ P := Ideal.map_le_iff_le_comap.2 fun f hf ↦ by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, hπε]
    exact hf
  refine ⟨by simpa [ε] using hJ (Ideal.mem_map_of_mem ε hB), ?_⟩
  have hεB : ε ((G.map τ).eval B) = (G.map (evalRingHom (t₁ + q * s))).eval (B.eval (q * s)) := by
    rw [map_eval_eq, map_map, hετ]
    rfl
  rw [← hεB]
  exact Ideal.pow_le_pow_right K.le_succ ((Ideal.map_pow ε J (K + 1) ▸
    Ideal.pow_right_mono hJ (K + 1)) (Ideal.mem_map_of_mem ε hHB))



end Polynomial

namespace Matrix



end Matrix

end POLY

end

-- Prove2me | solution 1 for POLY.Polynomial.sub_mem_pow_of_eval_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:08:38.808602+00:00
-- url     : https://prove2.me/submissions/fa6f6a03-743b-4267-b2e8-5bcc480fcbe3

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations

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



/-- **Uniqueness of a simple root modulo `𝔭^n`**: if `a ≡ b (mod 𝔭)`, both `f(a)` and `f(b)` lie
in `𝔭^n`, and `f'(b) ∉ 𝔭`, then `a ≡ b (mod 𝔭^n)`. -/
theorem _root_.solution {R : Type*} [CommRing R] {P : Ideal R} [P.IsMaximal]
    {f : R[X]} {a b : R} {n : ℕ} (hab : a - b ∈ P) (ha : f.eval a ∈ P ^ n)
    (hb : f.eval b ∈ P ^ n) (hd : f.derivative.eval b ∉ P) : a - b ∈ P ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨k, hk⟩ := binomExpansion f b (a - b)
  have hrad : (P ^ n).radical = P := by
    rw [Ideal.radical_pow P hn.ne', (inferInstance : P.IsPrime).radical]
  have hprim : (P ^ n).IsPrimary := by
    refine Ideal.isPrimary_of_isMaximal_radical ?_
    rw [hrad]
    infer_instance
  have hmul : (a - b) * (f.derivative.eval b + k * (a - b)) ∈ P ^ n := by
    have : (a - b) * (f.derivative.eval b + k * (a - b)) = f.eval a - f.eval b := by
      rw [show a = b + (a - b) by ring, hk]
      ring
    rw [this]
    exact Ideal.sub_mem _ ha hb
  rcases (Ideal.isPrimary_iff.1 hprim).2 hmul with h | h
  · exact h
  · rw [hrad] at h
    exact absurd ((P.add_mem_iff_left (P.mul_mem_left _ hab)).1 h) hd











end Polynomial

namespace Matrix



end Matrix

end POLY

end

-- Prove2me | solution 1 for POLY.Polynomial.exists_sub_mem_and_eval_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:05:56.613371+00:00
-- url     : https://prove2.me/submissions/204e3b52-828f-4c00-8a32-a5094a6bbd11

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

/-- **Newton's iteration** modulo powers of an ideal: if `f(b₀) ∈ J` and `w f'(b₀) ≡ 1` modulo
`J`, then for every `j` there is `b ≡ b₀ (mod J)` with `f(b) ∈ J^(j+1)`. -/
theorem _root_.solution {S : Type*} [CommRing S] {J : Ideal S} {f : S[X]}
    {b₀ w : S} (hf : f.eval b₀ ∈ J) (hw : 1 - w * f.derivative.eval b₀ ∈ J) (j : ℕ) :
    ∃ b, b - b₀ ∈ J ∧ f.eval b ∈ J ^ (j + 1) := by
  induction j with
  | zero => exact ⟨b₀, by simp, by simpa using hf⟩
  | succ j ih =>
    obtain ⟨b, hb, hfb⟩ := ih
    set E := f.eval b
    have hE : E ∈ J := Ideal.pow_le_self j.succ_ne_zero hfb
    obtain ⟨k, hk⟩ := binomExpansion f b (-(w * E))
    refine ⟨b + -(w * E), ?_, ?_⟩
    · have : b + -(w * E) - b₀ = (b - b₀) - w * E := by ring
      rw [this]
      exact J.sub_mem hb (J.mul_mem_left _ hE)
    · obtain ⟨z, hz⟩ := sub_dvd_eval_sub b b₀ (derivative f)
      have h1 : 1 - w * f.derivative.eval b ∈ J := by
        have : 1 - w * f.derivative.eval b =
            (1 - w * f.derivative.eval b₀) - w * ((b - b₀) * z) := by
          rw [← hz]
          ring
        rw [this]
        exact J.sub_mem hw (J.mul_mem_left _ (J.mul_mem_right _ hb))
      have : f.eval (b + -(w * E)) = E * (1 - w * f.derivative.eval b) + k * w ^ 2 * E ^ 2 := by
        rw [hk]
        ring
      rw [this]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ]
        exact Ideal.mul_mem_mul hfb h1
      · have hj : j + 1 + 1 ≤ (j + 1) * 2 := by omega
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hj ?_)
        rw [pow_mul]
        exact Ideal.pow_mem_pow hfb 2













end Polynomial

namespace Matrix



end Matrix

end POLY

end

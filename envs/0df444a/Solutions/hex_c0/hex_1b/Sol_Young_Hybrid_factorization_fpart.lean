-- Prove2me | solution 1 for Young.Hybrid.factorization_fpart
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:42.823077+00:00
-- url     : https://prove2.me/submissions/4b8ec6df-b68b-43dc-b6d3-3b9edf1eb0a5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

/-!
# The local splitting of a pair of moduli (Theorem 1.5, stage C: Definition 4.10)

For `q₁, q₂ ≥ 1` and a prime `p` write `v₁ = v_p(q₁)`, `v₂ = v_p(q₂)`. Definition 4.10 splits
`q₁ = q₁' q₁⁺ q₁⁻ r` by the local type of each prime of `q₁`:

* `q₁'` (`qO q₁ q₂`): the primes with `v₂ = 0`;
* `q₁⁺` (`qP q₁ q₂`): the primes with `0 < v₂ < v₁`;
* `q₁⁻` (`qM q₁ q₂`): the primes with `v₁ < v₂`;
* `r` (`qR q₁ q₂`): the primes with `v₁ = v₂`,

and symmetrically for `q₂`. The *outer tuple* is `(q₁⁺, q₁⁻, q₂⁺, q₂⁻, r)`; with
`X₁ = q₁⁺ q₁⁻ r` and `X₂ = q₂⁺ q₂⁻ r` we have `qᵢ = qᵢ' Xᵢ`.

The main result `sum_pairs_split` re-indexes a double sum over `(q₁, q₂)` as a sum over outer
tuples `o` and over pairs `(a, b)` with `(a, X₁X₂) = (b, X₁X₂) = (a, b) = 1`, via
`(q₁, q₂) = (a X₁, b X₂)`. The only coupling between `a` and `b` left is `(a, b) = 1`.
-/

open Finset

namespace Young.Hybrid



















section valuations

variable {q₁ q₂ : ℕ} (p : ℕ)






end valuations






























end Young.Hybrid



open Finset
open Young
open Young.Hybrid

open scoped Classical in
theorem solution (n : ℕ) (S : ℕ → Prop) (p : ℕ) :
    (fpart n S).factorization p = if S p then n.factorization p else 0 := by
  classical
  unfold fpart
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization
    (n := n) (f := n.factorization.filter S) (Finsupp.le_def.2 fun p ↦ by rw [Finsupp.filter_apply]; split_ifs <;> omega)]
  rw [Finsupp.filter_apply]

-- Prove2me | solution 1 for Young.Hybrid.coprime_iff_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:44.715954+00:00
-- url     : https://prove2.me/submissions/dba2e269-eae4-4b6e-b2ad-d41f48e259bd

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

theorem solution {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.Coprime a b ↔ ∀ p, a.factorization p = 0 ∨ b.factorization p = 0 := by
  constructor
  · intro h p
    by_cases hp : p.Prime
    · by_contra hc
      push_neg at hc
      have h1 := (hp.dvd_iff_one_le_factorization ha).2 (Nat.one_le_iff_ne_zero.2 hc.1)
      have h2 := (hp.dvd_iff_one_le_factorization hb).2 (Nat.one_le_iff_ne_zero.2 hc.2)
      exact hp.one_lt.ne' (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd h1 h2))
    · simp [hp]
  · intro h
    refine Nat.coprime_of_dvd fun k hk hka hkb ↦ ?_
    have h1 := (hk.dvd_iff_one_le_factorization ha).1 hka
    have h2 := (hk.dvd_iff_one_le_factorization hb).1 hkb
    rcases h k with h' | h' <;> omega

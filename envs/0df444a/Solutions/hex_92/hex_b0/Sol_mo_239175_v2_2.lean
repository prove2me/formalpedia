-- Prove2me | solution 2 for mo_239175_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:39.426891+00:00
-- url     : https://prove2.me/submissions/6908c450-4ae3-44b9-b62b-7a5e81beb011

import Mathlib
open Polynomial

/-!
# Non-unique factorisation in N[X]

Question: factorising in N[X] is not unique; the question gives the example
x^5+x^4+x^3+x^2+x+1 = (x^2-x+1)(x^2+x+1)(x+1) = (x^4+x^2+1)(x+1) = (x^3+1)(x^2+x+1).

Source: https://mathoverflow.net/questions/239175
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only the explicit example stated in the question (no algorithmic claim).
The first product has the coefficient -1, so it is stated in Z[X]; the two factorisations with
natural-number coefficients are stated in N[X] and are two genuinely different factorisations into
non-constant factors (the factor polynomials differ). Both are equal to the sextic.
-/

open Polynomial

theorem solution : ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) =
        (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X + 1)) ∧
    ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 4 + X ^ 2 + 1) * (X + 1)) ∧
    ((X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ[X]) = (X ^ 3 + 1) * (X ^ 2 + X + 1)) ∧
    ((X ^ 4 + X ^ 2 + 1 : ℕ[X]) ≠ X ^ 3 + 1) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have := congrArg (fun p : ℕ[X] => p.coeff 4) h
  simp [coeff_X_pow, coeff_one, coeff_X] at this

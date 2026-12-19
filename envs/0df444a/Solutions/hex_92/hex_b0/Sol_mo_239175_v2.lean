-- Prove2me | solution 1 for mo_239175_v2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:45:46.323336+00:00
-- url     : https://prove2.me/submissions/b13b39de-064f-4f4f-b512-6b5ff601b9a2

import Mathlib
set_option autoImplicit false

namespace MO239175

theorem main : ((Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) =
        (Polynomial.X ^ 2 - Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X + 1)) ∧
    ((Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) = (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) * (Polynomial.X + 1)) ∧
    ((Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) = (Polynomial.X ^ 3 + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1)) ∧
    ((Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : Polynomial ℕ) ≠ Polynomial.X ^ 3 + 1) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have := congrArg (fun p => Polynomial.coeff p 4) h
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at this

end MO239175

theorem solution : ((Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) =
        (Polynomial.X ^ 2 - Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X + 1)) ∧
    ((Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) = (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) * (Polynomial.X + 1)) ∧
    ((Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) = (Polynomial.X ^ 3 + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1)) ∧
    ((Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : Polynomial ℕ) ≠ Polynomial.X ^ 3 + 1) :=
  MO239175.main

-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a253062
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:12.311529+00:00
-- url     : https://prove2.me/submissions/54276af4-6149-4425-b34f-281fbc19fe65

import Mathlib
import Definitions.hex_7c.hex_d2.Def_Sublemma_Rem_oeis_a253062

set_option autoImplicit false

open Problem
open PowerSeries

namespace Problem

-- Restructures the merged proof by @Genbox (#44565): its rec/power-series argument is kept, while its F1-F3/G0-G2
-- copies become one fact, a(n+3) = 3a(n)+1 for n ≥ 10, since f(k+1,i) = 3 f(k,i) + 1.
lemma key (n : ℕ) : a (n + 13) = 3 * a (n + 10) + 1 := by
  have F (k i : ℕ) : f (k + 1) i = 3 * f k i + 1 := by
    have : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    simp only [f, Nat.pow_succ]
    split_ifs <;> omega
  show g _ = 3 * g _ + 1
  simp only [g, show (n + 13) % 3 = (n + 10) % 3 by omega]
  rw [show ∀ s ≤ 3, (n + 13 - s) / 3 - 2 = (n + 10 - s) / 3 - 2 + 1 by intros; omega, F]
  split_ifs <;> omega

lemma rec (n : ℕ) (hn : 11 ≤ n) : (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  by_cases h : n ≤ 13
  · interval_cases n <;> decide +kernel
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have := key (m + 1); have := key m
    simp only [show m + 14 - 1 = m + 13 by omega, show m + 14 - 3 = m + 1 + 10 by omega,
      show m + 14 - 4 = m + 10 by omega, show m + 14 = m + 1 + 13 by omega]
    omega

end Problem
open PowerSeries Problem in
theorem solution :
    (∀ n : ℕ, 11 ≤ n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧)) := by
  refine ⟨rec, ?_⟩
  rw [show (mk fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) = mk (fun n => (a n : ℤ)) -
      mk (fun n => (a n : ℤ)) * X ^ 1 - C 3 * (mk (fun n => (a n : ℤ)) * X ^ 3)
      + C 3 * (mk (fun n => (a n : ℤ)) * X ^ 4) by rw [map_ofNat]; ring,
    show (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧)
      = X ^ 2 + X ^ 3 + X ^ 4 - X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 10 by ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hn : n ≤ 14
  · interval_cases n <;> simp [a, g, f]
  · have := rec n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    omega

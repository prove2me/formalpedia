-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a251743
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:11.567533+00:00
-- url     : https://prove2.me/submissions/4691275e-8328-4907-8a48-c6d9874fee10

import Mathlib
import Definitions.hex_cd.hex_54.Def_Sublemma_Rem_oeis_a251743

set_option autoImplicit false

open Problem

open PowerSeries

namespace Problem

theorem gform (n : ℕ) : (a n : ℚ) = (3 * 2 ^ n + 2 ^ (1 + 2 * n) - 5) / 3 := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    have e : a (n + 1) = a n + (2 ^ (n + 1) + Nat.choose (2 ^ (n + 1)) 2) := by
      unfold a
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [e]
    push_cast [Nat.cast_choose_two, ih]
    ring

theorem coeffG (m : ℕ) : coeff m G = (3 * 2 ^ m + 2 ^ (1 + 2 * m) - 5) / 3 := by
  unfold G
  rw [coeff_mk]
  split_ifs with h
  · subst h; norm_num
  · exact gform m

end Problem

open Problem in
theorem solution :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (3 * 2 ^ n + 2 ^ (1 + 2 * n) - 5) / 3) ∧
    (∀ n : ℕ, 4 < n →
      (a n : ℤ) = 6 * a (n - 1) - 7 * a (n - 2) - 6 * a (n - 3) + 8 * a (n - 4)) ∧
    G * ((PowerSeries.X - 1) * (2 * PowerSeries.X - 1) * (4 * PowerSeries.X - 1)) =
      PowerSeries.X * (8 * PowerSeries.X - 3) := by
  refine ⟨fun n _ => gform n, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    qify
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, Nat.add_sub_cancel, gform]
    ring
  · rw [show G * ((X - 1) * (2 * X - 1) * (4 * X - 1))
        = C 8 * (G * X ^ 3) - C 14 * (G * X ^ 2) + C 7 * (G * X ^ 1) - G by
        simp only [map_ofNat]; ring,
      show X * (8 * X - 3 : PowerSeries ℚ) = C 8 * X ^ 2 - C 3 * X ^ 1 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeffG]
    rcases n with _ | _ | _ | n
    · norm_num
    · norm_num
    · norm_num
    · simp only [show n + 1 + 1 + 1 - 3 = n from by omega, show n + 1 + 1 + 1 - 2 = n + 1 from by omega,
        show n + 1 + 1 + 1 - 1 = n + 2 from by omega]
      simp
      ring

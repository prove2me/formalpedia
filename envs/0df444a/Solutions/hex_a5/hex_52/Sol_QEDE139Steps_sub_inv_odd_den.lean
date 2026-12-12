-- Prove2me | solution 1 for QEDE139Steps.sub_inv_odd_den
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-12T02:04:30.671213+00:00
-- url     : https://prove2.me/submissions/97e8c0b4-b5c6-4422-9385-47477c94da5c

import Mathlib
import Definitions.hex_2e.hex_c9.Def_QED_E139

theorem solution (y : ℚ) (n : ℕ) (hy : Odd y.den) (hn : Odd n) :
    Odd (y - 1 / (n : ℚ)).den := by
  have hdvd := Rat.sub_den_dvd y (1 / (n : ℚ))
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_odd_zero hn)
  have hinv : (1 / (n : ℚ)).den = n := by
    rw [one_div, Rat.inv_natCast_den, if_neg hn0]
  rw [hinv] at hdvd
  exact Odd.of_dvd_nat (Nat.odd_mul.mpr ⟨hy, hn⟩) hdvd

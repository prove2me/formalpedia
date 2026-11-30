-- Prove2me | solution 2 for cousin_semiprime_sigma_four
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-28T00:47:51.786041+00:00
-- url     : https://prove2.me/submissions/990528dd-1104-482a-bdf1-8c30700bdbd5

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_7f.hex_90.Thm_cousin_semiprime_sum_divisors

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    (∑ d ∈ n.divisors, d) % 4 = 0 := by
  obtain ⟨p, hp, hq, rfl, hσ⟩ := cousin_semiprime_sum_divisors n h
  have hpe : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hq
      exact absurd hq (by norm_num)
    · exact hodd
  rw [hσ]
  have h2a : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2b : 2 ∣ p + 5 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨c, hc1⟩ := h2a
  obtain ⟨d, hd1⟩ := h2b
  have h4 : 4 ∣ (p + 1) * (p + 5) := ⟨c * d, by rw [hc1, hd1]; ring⟩
  exact Nat.dvd_iff_mod_eq_zero.mp h4

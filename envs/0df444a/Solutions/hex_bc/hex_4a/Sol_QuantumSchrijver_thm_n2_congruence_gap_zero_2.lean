-- Prove2me | solution 2 for QuantumSchrijver.thm_n2_congruence_gap_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:43:59.791376+00:00
-- url     : https://prove2.me/submissions/380910c1-7c7a-42a7-9ad1-3ff8d0db416d

import Theorems.hex_b1.hex_59.Thm_QuantumSchrijver_thm_comonotonic_density_factor

open QuantumSchrijver

theorem solution (a b S : Int) (hsum : a + b = S) :
    a * (S - a) = b * (S - b) := by
  have hfac := thm_comonotonic_density_factor a b S
  have h0 : S - a - b = 0 := by omega
  rw [h0, Int.mul_zero] at hfac
  omega

-- Prove2me | solution 1 for QuantumSchrijver.thm_psi3_case2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:45:01.541275+00:00
-- url     : https://prove2.me/submissions/19403292-348f-48f5-a376-6a3203238979

import Theorems.hex_52.hex_a9.Thm_QuantumSchrijver_sq_nonneg
import Theorems.hex_86.hex_fd.Thm_QuantumSchrijver_thm_psi3_case2_identity

open QuantumSchrijver

theorem solution (s S : Int) (hs0 : 0 ≤ s) (hsS : s ≤ S) :
    (S * S - 2 * (s * (S - s))) * (S * S - 2 * (s * (S - s)))
      ≤ (S * S - 3 * (s * (S - s))) * (S * S) := by
  have hid := thm_psi3_case2_identity s S
  have h1 : 0 ≤ s * (S - s) := Int.mul_nonneg hs0 (Int.sub_nonneg.mpr hsS)
  have h2 : 0 ≤ (S - 2 * s) * (S - 2 * s) := sq_nonneg (S - 2 * s)
  have h3 : 0 ≤ s * (S - s) * ((S - 2 * s) * (S - 2 * s)) := Int.mul_nonneg h1 h2
  omega

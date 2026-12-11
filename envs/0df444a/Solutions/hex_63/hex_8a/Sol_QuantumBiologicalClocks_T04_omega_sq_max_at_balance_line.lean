-- Prove2me | solution 1 for QuantumBiologicalClocks.T04_omega_sq_max_at_balance_line
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:13:09.344107+00:00
-- url     : https://prove2.me/submissions/bece8df4-8599-47e6-a3bc-a03305f760bc

import Theorems.hex_15.hex_5a.Thm_QuantumBiologicalClocks_sq_nonneg

open QuantumBiologicalClocks

theorem solution (Om S two_gp : Int) :
    64 * Om * Om - (S - two_gp) * (S - two_gp) ≤ 64 * Om * Om := by
  have hsq : 0 ≤ (S - two_gp) * (S - two_gp) := sq_nonneg (S - two_gp)
  omega

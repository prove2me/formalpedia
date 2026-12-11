-- Prove2me | solution 1 for QuantumBiologicalClocks.T05_dephasing_accelerates_clock
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:13:26.162644+00:00
-- url     : https://prove2.me/submissions/1333addc-36f9-47be-a17b-6befd0c0895b

import Theorems.hex_0a.hex_22.Thm_QuantumBiologicalClocks_diff_of_sq

open QuantumBiologicalClocks

theorem solution (Om S g1 g2 : Int)
    (_h1 : 0 ≤ g1) (h12 : g1 < g2) (h2 : g2 ≤ S) :
    64 * Om * Om - (S - g1) * (S - g1) < 64 * Om * Om - (S - g2) * (S - g2) := by
  have hdiff : (S - g1) * (S - g1) - (S - g2) * (S - g2)
      = ((S - g1) - (S - g2)) * ((S - g1) + (S - g2)) := (diff_of_sq (S - g1) (S - g2)).symm
  have hpos : 0 < ((S - g1) - (S - g2)) * ((S - g1) + (S - g2)) :=
    Int.mul_pos (by omega) (by omega)
  omega

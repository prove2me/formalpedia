-- Prove2me | solution 1 for DegenerateFlexibleColoring.T09_universal_Gd_is_d_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:48:16.302536+00:00
-- url     : https://prove2.me/submissions/17266bec-3dea-4fbd-a4d7-d80dffa7d897

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d i j : Nat) (hd : 2 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ d) (hj : 1 ≤ j ∧ j ≤ d - 1) :
    0 ≤ d ∧ i ≤ d ∧ d ≤ d ∧ j + 1 ≤ d ∧ d ≤ d := by
  omega

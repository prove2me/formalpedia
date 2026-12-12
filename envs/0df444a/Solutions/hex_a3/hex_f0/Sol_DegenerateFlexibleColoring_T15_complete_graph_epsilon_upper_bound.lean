-- Prove2me | solution 1 for DegenerateFlexibleColoring.T15_complete_graph_epsilon_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:49:45.951576+00:00
-- url     : https://prove2.me/submissions/731e7244-aa21-4d62-bc05-8c67b138fd59

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d a b : Nat) (h : a * (d + 1) ≤ b * 1) :
    a * (d + 1) ≤ b := by
  omega

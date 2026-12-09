-- Prove2me | solution 1 for PauliWeylQuantumRicci.depolarizing_d_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:13:50.299619+00:00
-- url     : https://prove2.me/submissions/9371bd60-40b7-4190-8b41-72dcc44c10f8

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution :
    (2 * 2 * (2 + 3)) * 3 = 10 * (2 * (2 + 1)) ∧
    (3 * 3 * (3 + 3)) * 4 = 27 * (2 * (3 + 1)) ∧
    (4 * 4 * (4 + 3)) * 5 = 56 * (2 * (4 + 1)) ∧
    (8 * 8 * (8 + 3)) * 9 = 352 * (2 * (8 + 1)) := by
  omega

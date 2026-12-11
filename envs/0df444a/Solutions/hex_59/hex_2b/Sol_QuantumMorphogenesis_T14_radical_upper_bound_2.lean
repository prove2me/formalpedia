-- Prove2me | solution 2 for QuantumMorphogenesis.T14_radical_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:21:02.398975+00:00
-- url     : https://prove2.me/submissions/10787cb9-61c5-49d1-9adf-cf5d9f218aae

import Theorems.hex_25.hex_6d.Thm_QuantumMorphogenesis_T13_equal_decay_completing_square
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (a b u : Int) :
    4 * ((a + u) * (b - u)) ≤ (a + b) * (a + b) := by
  have hid := T13_equal_decay_completing_square a b u
  have hsq : 0 ≤ (2 * u - (b - a)) * (2 * u - (b - a)) := sq_nonneg_int (2 * u - (b - a))
  omega

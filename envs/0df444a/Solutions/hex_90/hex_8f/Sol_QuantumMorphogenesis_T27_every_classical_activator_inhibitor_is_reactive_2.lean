-- Prove2me | solution 2 for QuantumMorphogenesis.T27_every_classical_activator_inhibitor_is_reactive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:24:28.451266+00:00
-- url     : https://prove2.me/submissions/6a1c51bf-8064-4cdd-b6e4-8b8333667d9a

import Theorems.hex_b5.hex_1b.Thm_QuantumMorphogenesis_mul_pos_int
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (g1 g2 a b : Int)
    (hg1 : g1 < 0) (hg2 : 0 < g2) :
    0 < (a + b) * (a + b) - 4 * (g1 * g2) := by
  have hsq : 0 ≤ (a + b) * (a + b) := sq_nonneg_int (a + b)
  have hneg : 0 < (-g1) * g2 := mul_pos_int (by omega) hg2
  have heq : (-g1) * g2 = -(g1 * g2) := Int.neg_mul g1 g2
  omega

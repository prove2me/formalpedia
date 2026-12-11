-- Prove2me | solution 1 for QuantumEntanglementCatalysis.fixed_qubit_catalyst_nmin_bernoulli_divergence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:33:03.914961+00:00
-- url     : https://prove2.me/submissions/6349c58d-558d-451b-b941-15bfdce7d359

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (a b n : Int)
    (ha : 0 < a) (hb : 5 * a < b) (hn : 1 ≤ n)
    (hlim : (n - 1) * (43 * n - 2) * a < 10 * n * (b - 5 * a)) :
    let q1 := b - 5 * a
    0 < 10 * n * q1 ∧
    (20 * q1 - 2 * (n - 1) * a) * (20 * q1 - 2 * a + n * (43 * a))
      - (20 * q1) * (20 * q1 + 40 * n * a)
      = 2 * a * (10 * n * q1 - (n - 1) * (43 * n - 2) * a) ∧
    (20 * q1) * (20 * q1 + 40 * n * a)
      < (20 * q1 - 2 * (n - 1) * a) * (20 * q1 - 2 * a + n * (43 * a)) := by
  dsimp only
  have hnq1 : 0 < 10 * n * (b - 5 * a) := mul_pos_int (by omega) (by omega)
  have hident : (20 * (b - 5 * a) - 2 * (n - 1) * a) * (20 * (b - 5 * a) - 2 * a + n * (43 * a))
      - (20 * (b - 5 * a)) * (20 * (b - 5 * a) + 40 * n * a)
      = 2 * a * (10 * n * (b - 5 * a) - (n - 1) * (43 * n - 2) * a) := by grind
  have hpos : 0 < 2 * a * (10 * n * (b - 5 * a) - (n - 1) * (43 * n - 2) * a) :=
    mul_pos_int (by omega) (by omega)
  exact ⟨hnq1, hident, by omega⟩
